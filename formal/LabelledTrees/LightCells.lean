import LabelledTrees.NullCover

/-!
# The convergence side of the Hausdorff criterion

Off the bad set at the relevant scale each meeting cylinder carries
a small mass. Only the expected mass of the bad set is needed.
The measure may depend on the random tree and need not be normalized.
-/

namespace LabelledTrees

open MeasureTheory Filter Set Topology Metric EMetric
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- At suitable scales n(i) + k, all pieces needed to cover U carry at
most a/M off the bad set. In the application B is the OSC packing
constant and M is an arbitrary density threshold. -/
def CellCover (μ : Measure X) (bad : ℕ → Set X) (h : ℝ≥0∞ → ℝ≥0∞)
    (M B : ℕ) : Prop :=
  ∀ k : ℕ, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ U : Set X, ediam U ≤ ε →
    ∃ (n : Fin B → ℕ) (a : ℝ≥0∞) (C : Fin B → Set X),
      U ⊆ ⋃ i, C i ∧ (∀ i, M * μ (C i ∩ (bad (n i + k))ᶜ) ≤ a) ∧
      B * a ≤ h (ediam U)

/-- Removing a tail of bad sets controls the metric Hausdorff measure. -/
theorem CellCover.dominates {μ : Measure X} {bad : ℕ → Set X}
    {h : ℝ≥0∞ → ℝ≥0∞} {M B : ℕ} (H : CellCover μ bad h M B)
    (hm : ∀ n, MeasurableSet (bad n)) (k : ℕ) :
    (M : ℝ≥0∞) • μ.restrict (⋃ i : ℕ, bad (i + k))ᶜ ≤ Measure.mkMetric h := by
  obtain ⟨ε, hε, hcell⟩ := H k
  apply Measure.le_mkMetric _ _ ε hε
  intro U hU
  obtain ⟨n, a, C, hc, hb, ha⟩ := hcell U hU
  let ν := μ.restrict (⋃ i : ℕ, bad (i + k))ᶜ
  have hgood : MeasurableSet (⋃ i : ℕ, bad (i + k))ᶜ :=
    (MeasurableSet.iUnion (fun i ↦ hm _)).compl
  have hi : ∀ i, (M : ℝ≥0∞) * ν (C i) ≤ a := by
    intro i
    unfold ν
    rw [Measure.restrict_apply' hgood]
    have hsub := compl_subset_compl.mpr
      (subset_iUnion (fun j ↦ bad (j + k)) (n i))
    exact (mul_le_mul_right (measure_mono (inter_subset_inter_right (C i) hsub)) _).trans (hb i)
  rw [Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ (M : ℝ≥0∞) * ∑' i, ν (C i) :=
        mul_le_mul_right ((measure_mono hc).trans (measure_iUnion_le C)) _
    _ ≤ _ := by
      rw [tsum_fintype, Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum (fun i _ ↦ hi i))
      simpa using ha

theorem infinite_of_light_cells {μ : Measure X} {bad : ℕ → ℕ → Set X}
    {A : Set X} {h : ℝ≥0∞ → ℝ≥0∞} {B : ℕ}
    (hpos : 0 < μ A) (hm : ∀ M i, MeasurableSet (bad M i))
    (hc : ∀ M, CellCover μ (bad M) h M B)
    (hfin : ∀ M, (∑' n, μ (bad M n)) ≠ ⊤) :
    Measure.mkMetric h A = ⊤ := by
  obtain ⟨a, ha, ha'⟩ := exists_between hpos
  by_contra hne
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt ha.ne' hne
  have ht := (ENNReal.tendsto_sum_nat_add _ (hfin M)).const_add a
  rw [add_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds ha')).exists
  let E := ⋃ i : ℕ, bad M (i + k)
  have hE : MeasurableSet E := MeasurableSet.iUnion (fun i ↦ hm M _)
  have haE : a ≤ μ (A ∩ Eᶜ) := by
    by_contra! hlt
    have hsub : A ⊆ (A ∩ Eᶜ) ∪ E := by
      intro x hx
      by_cases h : x ∈ E
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    apply hk.not_ge
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
      (add_le_add hlt.le (measure_iUnion_le (fun i ↦ bad M (i + k))))
  have hd := (hc M).dominates (hm M) k A
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hE.compl] at hd
  exact hM.not_ge ((mul_le_mul_right haE M).trans hd)

/-- Summability of the expected bad mass implies the almost sure
conclusion on the entire random set. -/
theorem infinite_of_convergence (P : Measure Ω) (μ : Ω → Measure X)
    (A : Ω → Set X) (h : ℝ≥0∞ → ℝ≥0∞) (bad : ℕ → ℕ → Ω → Set X)
    {B : ℕ} {L : ℕ → ℝ} {κ : ℝ} (hL : ∀ i, 0 < L i)
    (hsum : Summable (fun i ↦ L i ^ (-κ)))
    (hpos : ∀ᵐ ω ∂P, 0 < μ ω (A ω))
    (hm : ∀ M i ω, MeasurableSet (bad M i ω))
    (hc : ∀ᵐ ω ∂P, ∀ M, CellCover (μ ω) (fun i ↦ bad M i ω) h M B)
    (hb : ∀ M i, Measurable (fun ω ↦ μ ω (bad M i ω)))
    (htail : ∀ M, ∃ K : ℝ, 0 ≤ K ∧ ∀ i,
      (∫⁻ ω, μ ω (bad M i ω) ∂P) ≤ ENNReal.ofReal (K * L i ^ (-κ))) :
    ∀ᵐ ω ∂P, Measure.mkMetric h (A ω) = ⊤ := by
  have hfin : ∀ᵐ ω ∂P, ∀ M, (∑' i, μ ω (bad M i ω)) ≠ ⊤ := by
    rw [ae_all_iff]
    intro M
    obtain ⟨K, hK, hk⟩ := htail M
    have hi : (∫⁻ ω, ∑' i, μ ω (bad M i ω) ∂P) ≠ ⊤ := by
      rw [lintegral_tsum (fun i ↦ (hb M i).aemeasurable)]
      apply ne_of_lt
      apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hk)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg hK
        (Real.rpow_nonneg (hL i).le _)) (hsum.mul_left K)]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum (hb M)) hi] with ω hω
    exact hω.ne
  filter_upwards [hpos, hc, hfin] with ω hω hcov hf
  exact infinite_of_light_cells (bad := fun M i ↦ bad M i ω) hω
    (fun M i ↦ hm M i ω) hcov hf

end LabelledTrees
