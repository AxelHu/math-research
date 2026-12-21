import SliceCoarea.Maximal
import SliceCoarea.Fine

/-! Source-cell successes need not be finite-prefix events. Uniformly
positive frequency on every late cylinder gives full measure. Disintegration
then gives fine compact tests at almost every point of almost every fibre. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

section Cells

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {P : Measure X} [IsFiniteMeasure P] [P.OuterRegular]

/-- Cylinders in an order refining generation, with arbitrarily late cells
inside every neighbourhood. -/
structure Cells (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  C : ℕ → Set X
  ordered : OrderedCells C
  meas : ∀ i, MeasurableSet (C i)
  base : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∀ n, ∃ i ≥ n, x ∈ C i ∧ C i ⊆ U

/-- For a fixed test and scale, the constants may depend on both. -/
def FrequentIn (P : Measure X) (T : Cells X) (E : Set X) : Prop :=
  ∃ a : ℝ≥0∞, 0 < a ∧ ∃ n, ∀ i ≥ n, a * P (T.C i) ≤ P (T.C i ∩ E)

theorem ae_of_frequent {T : Cells X} {E : Set X} (hE : MeasurableSet E)
    (h : FrequentIn P T E) : ∀ᵐ x ∂P, x ∈ E := by
  obtain ⟨a, ha, n, hf⟩ := h
  rw [ae_iff]
  change P Eᶜ = 0
  by_contra hne
  have hpos := ENNReal.mul_pos ha.ne' hne
  obtain ⟨U, hEU, hopen, _, hsmall⟩ := hE.compl.exists_isOpen_diff_lt
    (measure_ne_top P Eᶜ) hpos.ne'
  let good : ℕ → Prop := fun i => n ≤ i ∧ T.C i ⊆ U
  let I := firstHit T.C good
  have hcov : Eᶜ ⊆ ⋃ i : I, T.C i := by
    refine Subset.trans ?_ (firstHit_cover T.ordered good)
    intro x hx
    obtain ⟨i, hi, hxi, hsub⟩ := T.base U hopen x (hEU hx) n
    exact ⟨i, ⟨hi, hsub⟩, hxi⟩
  have hdis : Pairwise fun i j : I => Disjoint (T.C i ∩ E) (T.C j ∩ E) := by
    intro i j hij
    exact (firstHit_disjoint T.C good i j hij).mono inter_subset_left inter_subset_left
  apply hsmall.not_ge
  calc
    _ ≤ a * ∑' i : I, P (T.C i) :=
      mul_le_mul_right ((measure_mono hcov).trans (measure_iUnion_le _)) _
    _ = ∑' i : I, a * P (T.C i) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i : I, P (T.C i ∩ E) :=
      ENNReal.tsum_le_tsum (fun i => hf i i.property.1.1)
    _ = P (⋃ i : I, T.C i ∩ E) :=
      (measure_iUnion hdis (fun i => (T.meas i).inter hE)).symm
    _ ≤ P (U \ Eᶜ) := by
      apply measure_mono
      intro x hx
      obtain ⟨i, hxi, hxE⟩ := mem_iUnion.mp hx
      exact ⟨i.property.1.2 hxi, fun hxc => hxc hxE⟩

end Cells

variable {X Y ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [Countable ι] {P : Measure X} [IsFiniteMeasure P]
  [P.OuterRegular] {ν : Measure Y} {F : X → Y} {m : Y → Measure X}

/-- The required properties of a Lebesgue-reference conditional kernel.
No probability normalization on the individual fibres is required. -/
structure FibreLaw (P : Measure X) (ν : Measure Y) (F : X → Y)
    (m : Y → Measure X) : Prop where
  map_meas : Measurable F
  kernel : ∀ A : Set X, MeasurableSet A → Measurable fun y => m y A
  integral : ∀ A : Set X, MeasurableSet A → P A = ∫⁻ y, m y A ∂ν
  support : ∀ᵐ y ∂ν, ∀ᵐ x ∂m y, F x = y

/-- Success on the source at resolution ε. -/
def hit (F : X → Y) (m : Y → Measure X) (B : ι → Set X)
    (d : ℝ) (K : ℝ≥0∞) (ε : ℝ) : Set X :=
  {x | ∃ i ∈ high (m (F x)) B d K, x ∈ B i ∧ diam (B i) < ε}

theorem FibreLaw.ae_fine (L : FibreLaw P ν F m) {B : ι → Set X}
    (hc : ∀ i, IsCompact (B i)) {T : Cells X} {d : ℝ} {K : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → FrequentIn P T (hit F m B d K ε)) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂m y, FineAt B (high (m y) B d K) x := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let E (n : ℕ) := hit F m B d K (r n)
  have hmeas (n : ℕ) : MeasurableSet (E n) := by
    have heq : E n = ⋃ i, {x | ediam (B i) ^ d ≤ K * m (F x) (B i)} ∩
        (B i ∩ { _x : X | diam (B i) < r n}) := by
      ext x
      simp [E, hit, high]
    rw [heq]
    refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_
      ((hc i).measurableSet.inter (MeasurableSet.const _))
    exact measurableSet_le measurable_const
      (((L.kernel _ (hc i).measurableSet).comp L.map_meas).const_mul K)
  have hfull (n : ℕ) : ∀ᵐ y ∂ν, ∀ᵐ x ∂m y, x ∈ E n := by
    have hsrc : ∀ᵐ x ∂P, x ∈ E n :=
      ae_of_frequent (hmeas n) (h _ (by unfold r; positivity))
    have hz : P (E n)ᶜ = 0 := ae_iff.mp hsrc
    rw [L.integral _ (hmeas n).compl,
      lintegral_eq_zero_iff (L.kernel _ (hmeas n).compl)] at hz
    exact hz.mono fun _ hy => ae_iff.mpr hy
  have hall := ae_all_iff.mpr hfull
  filter_upwards [hall, L.support] with y hy hs
  filter_upwards [ae_all_iff.mpr hy, hs] with x hx hxy
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hi : ∃ i ∈ high (m (F x)) B d K, x ∈ B i ∧ diam (B i) < r n := hx n
  rw [hxy] at hi
  obtain ⟨i, h1, h2, h3⟩ := hi
  exact ⟨i, h1, h2, h3.trans hn⟩

end SliceCoarea
