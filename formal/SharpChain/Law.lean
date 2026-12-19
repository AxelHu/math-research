import SharpChain.Product

noncomputable section

namespace SharpChain

open MeasureTheory
open scoped ENNReal
open Sample

variable {α : Type*} [MeasurableSpace α] [PartialOrder α]

/-- All possible masses outside finite chains, including the empty chain. -/
def outsideMasses (μ : Measure α) : Set ℝ :=
  {z | ∃ C : Finset α, LinearSet C ∧ z = μ.real (C : Set α)ᶜ}

def chainDistance (μ : Measure α) : ℝ := sInf (outsideMasses μ)

theorem outside_nonempty (μ : Measure α) : (outsideMasses μ).Nonempty :=
  ⟨_, ∅, fun _ _ hx _ => (Finset.notMem_empty _ hx).elim, rfl⟩

theorem distance_nonneg (μ : Measure α) : 0 ≤ chainDistance μ := by
  apply le_csInf (outside_nonempty μ)
  rintro z ⟨C, _, rfl⟩
  exact ENNReal.toReal_nonneg

theorem distance_le (μ : Measure α) (C : Finset α) (hc : LinearSet C) :
    chainDistance μ ≤ μ.real (C : Set α)ᶜ := by
  apply csInf_le _ (show μ.real (C : Set α)ᶜ ∈ outsideMasses μ from ⟨C, hc, rfl⟩)
  refine ⟨0, ?_⟩
  rintro z ⟨C', _, rfl⟩
  exact ENNReal.toReal_nonneg

variable [OrderBot α] [OrderTop α] {r : α → ℕ}

/-- Any common nonnegative lower bound on the masses outside chains satisfies
the asserted inequality for a probability measure. -/
theorem prob_bound (μ : Measure α) [IsProbabilityMeasure μ]
    (ho : MeasurableSet (orderedEvent α)) (hr : RectRank r) (hd : 2 ≤ r ⊤)
    {m : ℝ} (hm : 0 ≤ m) (he : ∀ C : Finset α, LinearSet C → m ≤ μ.real (C : Set α)ᶜ) :
    m ^ 2 ≤ Path.sharp (r ⊤) * (μ.prod μ).real (crossings α) := by
  haveI := singletons ho
  apply sampled_bound ho hr hd hm
  intro C hc
  have h := he C hc
  rw [measureReal_compl C.measurableSet, probReal_univ, ← sum_measureReal_singleton C] at h
  exact h

/-- The sharp upper bound for all finite measures on a bounded partial order
with the forbidden-rectangle condition. Joint measurability of the order is
the only measurable structure needed. -/
theorem measure_bound (μ : Measure α) [IsFiniteMeasure μ]
    (ho : MeasurableSet (orderedEvent α)) (hr : RectRank r) (hd : 2 ≤ r ⊤) :
    chainDistance μ ^ 2 ≤ Path.sharp (r ⊤) * (μ.prod μ).real (crossings α) := by
  by_cases hz : μ = 0
  · have he := distance_le μ ∅ (fun _ _ hx _ => (Finset.notMem_empty _ hx).elim)
    have hzero : chainDistance μ = 0 :=
      le_antisymm (by simpa [hz, measureReal_def] using he) (distance_nonneg μ)
    rw [hzero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Path.sharp_pos hd).le ENNReal.toReal_nonneg
  have hμ : μ Set.univ ≠ 0 := by
    intro h
    apply hz
    ext s _
    change μ s = 0
    exact le_antisymm ((measure_mono (Set.subset_univ s)).trans h.le) bot_le
  let c := (μ Set.univ)⁻¹
  have hc : 0 < c.toReal := by
    rw [show c = (μ Set.univ)⁻¹ from rfl, ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hμ (measure_ne_top _ _))
  haveI hp : IsProbabilityMeasure (c • μ) := by
    apply isProbabilityMeasure_iff.mpr
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ (measure_ne_top _ _)
  have hleft : ∀ C : Finset α, LinearSet C →
      c.toReal * chainDistance μ ≤ (c • μ).real (C : Set α)ᶜ := by
    intro C hC
    rw [measureReal_ennreal_smul_apply]
    exact mul_le_mul_of_nonneg_left (distance_le μ C hC) hc.le
  have h := prob_bound (c • μ) ho hr hd (mul_nonneg hc.le (distance_nonneg μ)) hleft
  have he : (c • μ).prod (c • μ) = c • c • μ.prod μ := by
    rw [Measure.prod_smul_left, ← Measure.prod_swap (μ := c • μ) (ν := μ),
      Measure.prod_smul_left, Measure.map_smul, Measure.prod_swap]
  rw [he, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  linarith only [h]

end SharpChain

namespace SharpChain

open MeasureTheory

/-- Rank differences can be used directly. In particular neither a modular
rank nor a measurable rank is assumed. -/
theorem sharp_measure {X : Type*} [MeasurableSpace X] [SemilatticeSup X]
    [OrderBot X] [OrderTop X] (μ : Measure X) [IsFiniteMeasure μ]
    (ho : MeasurableSet {z : X × X | z.1 ≤ z.2})
    {r : X → ℕ} (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥) :
    chainDistance μ ^ 2 ≤
      Path.sharp (r ⊤ - r ⊥) * (μ.prod μ).real {z | ¬ z.2 ≤ z.1 ∧ ¬ z.1 ≤ z.2} := by
  have hr' : StrictMono (fun x => r x - r ⊥) := by
    intro x y h
    have hx := hr.monotone (bot_le : (⊥ : X) ≤ x)
    have h' := hr h
    dsimp
    omega
  exact measure_bound μ ho (RectRank.of_sup hr') hd

end SharpChain
