import CutOverlaps.TrimComparison
import CutOverlaps.ExperimentSplit
import CutOverlaps.Applied
import CutOverlaps.LocalGain

/-! A good short continuation and the two endpoint tests give a
regular selection in the reference experiment. The word threshold
is the actual one used by the hierarchy. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}

def continuation (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] (b m : ℕ) : Cells (Path A) :=
  Cells.byLabel (block b m) (cylinder_measurable _) (finite_univ.subset (subset_univ _))

theorem continuation_later {G : Set (Path A)} {m : ℕ}
    (fixed : ∀ x ∈ G, (continuation A b m).atPoint x ⊆ G) : later b G := by
  intro x y same
  have eq : block b m x = block b m y := by
    funext i
    apply same
    omega
  exact ⟨fun h => fixed x h eq.symm,fun h => fixed y h eq⟩

omit [MeasurableSingletonClass A] in
theorem end_word (e : Ends p ν ε η) (j : ι) (b N : ℕ) (x : Path A)
    (hx : x ∈ (e.rejected j b N)ᶜ) {y : Path A} (same : block 0 b y = block 0 b x) :
    y ∈ (e.rejected j b N)ᶜ := by
  change ¬ (block 0 b y ∈ discarded p (ν j) e.D ε b ∨
    wordProb p (block 0 b y) < wordFloor (Fintype.card A) N)
  rw [same]
  exact hx

variable [Nonempty A]

theorem end_large (e : Ends p ν ε η) (j : ι) (small : η ≤ 1/8)
    (size : b ≤ N) (pos : 1 ≤ N) :
    1/2 ≤ p.law.real (e.rejected j b N)ᶜ := by
  have bound := e.rejected_mass j size
  have power : (1/4:ℝ)^N ≤ 1/4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) pos
  have u := measureReal_union_le (μ := p.law) (e.rejected j b N) (e.rejected j b N)ᶜ
  rw [union_compl_self,probReal_univ] at u
  linarith only [small,power,bound,u]

variable [∀ j, IsProbabilityMeasure (ν j)]

theorem regular (e : Ends p ν ε η) (j : ι) (b N : ℕ)
    (pos : 0 < β) (cap : β ≤ 1) (accuracy : ε ≤ β/16)
    {m : ℕ} {G : Set (Path A)} (mG : MeasurableSet G)
    (fixed : ∀ x ∈ G, (continuation A b m).atPoint x ⊆ G)
    (small : (experiment p b (ν j)).real Gᶜ ≤ 1/4) :
    Regular (experiment p b (ν j)) (words A b) (continuation A b m)
      (e.rejected j b N)ᶜ G (high p.law (experiment p b (ν j)) e.D) β := by
  let Q := experiment p b (ν j)
  refine ⟨pos,cap,(e.rejected_measurable _ _ _).compl,mG,high_measurable _ _ _,
    fun x hx _ h => end_word e j b N x hx h,fixed,?_,?_⟩
  · intro x
    have hl : later b Gᶜ := fun x y h => not_congr (continuation_later fixed x y h)
    have h : Q.real (Gᶜ ∩ wordEvent (block 0 b x)) =
        Q.real Gᶜ * Q.real (wordEvent (block 0 b x)) := by
      rw [measureReal_def,independent_tail _ hl mG.compl,ENNReal.toReal_mul]
      rfl
    exact h.trans_le (mul_le_mul_of_nonneg_right small measureReal_nonneg)
  intro x hx
  let U := wordEvent (block 0 b x)
  let B := high p.law Q e.D
  have low : Q.real (B ∩ U) / Q.real U ≤ β/16 :=
    (e.retained j b N hx).1.trans accuracy
  change Q.real (B ∩ U) ≤ β/16 * Q.real U
  rcases (show 0 ≤ Q.real U from measureReal_nonneg).eq_or_lt with z|u
  · rw [←z,mul_zero]
    exact (measureReal_mono inter_subset_right).trans_eq z.symm
  exact (div_le_iff₀ u).mp low

end CutOverlaps.Grid
