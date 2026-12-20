import TwoLines.Law

/-!
# The exact equal-weight self-conformal equation

A digit cylinder is the image of a half-open interval by insertion
of that digit. Translation invariance and a single dilation give the
same weight for every letter, including the Möbius letter.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal

def weight (N : ℕ) : ℝ≥0∞ := (2 * (N : ℝ≥0∞))⁻¹

theorem weight_pos (N : ℕ) : 0 < weight N := by
  unfold weight
  exact ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by simp) (by simp))

variable {N : ℕ} [NeZero N]

theorem insertDigit_image (i : Letter N) (S : Set ℝ) :
    insertDigit i '' S =
      (fun x => radix N * x) ⁻¹' ((fun y : ℝ => y - (enumerate N i).val) ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    change radix N * insertDigit i t - ((enumerate N i).val : ℝ) ∈ S
    rwa [insertDigit, mul_div_cancel₀ _ (radix_pos N).ne', add_sub_cancel_left]
  · intro ht
    refine ⟨radix N * x - (enumerate N i).val, ht, ?_⟩
    rw [insertDigit, add_sub_cancel, mul_div_cancel_left₀ _ (radix_pos N).ne']

theorem insertDigit_volume (i : Letter N) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (insertDigit i '' S) = weight N * volume S := by
  rw [insertDigit_image, Real.volume_preimage_mul_left (radix_pos N).ne',
      (measurePreserving_sub_right volume _).measure_preimage hS.nullMeasurableSet,
      abs_of_pos (inv_pos.mpr (radix_pos N)), ENNReal.ofReal_inv_of_pos (radix_pos N)]
  unfold weight radix
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast]
  norm_num

theorem insertDigit_image_measurable (i : Letter N) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (insertDigit i '' S) := by
  rw [insertDigit_image]
  exact (measurable_const.mul measurable_id) ((measurable_id.sub_const _) hS)

def tails (i : Letter N) (S : Set ℂ) :=
  code N ⁻¹' (f i ⁻¹' S) ∩ Ico (0 : ℝ) 1

theorem tails_measurable (i : Letter N) {S : Set ℂ} (hS : MeasurableSet S) :
    MeasurableSet (tails i S) :=
  ((code_measurable N) ((f_measurable i) hS)).inter measurableSet_Ico

theorem tails_disjoint (N : ℕ) [NeZero N] (S : Set ℂ) :
    Pairwise (fun i j : Letter N => Disjoint (insertDigit i '' tails i S)
      (insertDigit j '' tails j S)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  exact hne ((digit_insertDigit i hx.2).symm.trans
    ((congrArg (digit N) he.symm).trans (digit_insertDigit j hy.2)))

theorem digit_partition (N : ℕ) [NeZero N] (S : Set ℂ) :
    code N ⁻¹' S ∩ Ico (0 : ℝ) 1 = ⋃ i : Letter N, insertDigit i '' tails i S := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine mem_iUnion.mpr ⟨digit N x, shift N x, ⟨?_, shift_mem N h⟩, insertDigit_digit N h⟩
    change f (digit N x) (code N (shift N x)) ∈ S
    rwa [← code_eq N x]
  · intro hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    refine ⟨?_, insertDigit_mem i ht.2⟩
    change code N (insertDigit i t) ∈ S
    rw [code_insertDigit N i ht.2]
    exact ht.1

theorem law_stationary_apply (N : ℕ) [NeZero N] {S : Set ℂ} (hS : MeasurableSet S) :
    law N S = weight N * ∑ i : Letter N, law N (f i ⁻¹' S) := by
  rw [law_apply N hS, digit_partition, measure_iUnion (tails_disjoint N S)
      (fun i => insertDigit_image_measurable i (tails_measurable i hS)),
      tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [insertDigit_volume i (tails_measurable i hS), law_apply N (f_measurable i hS)]
  rfl

theorem law_stationary (N : ℕ) [NeZero N] :
    law N = weight N • ∑ i : Letter N, (law N).map (f i) := by
  ext S hS
  rw [law_stationary_apply N hS, Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (Measure.map_apply (f_measurable i) hS).symm

theorem support_mapsTo (i : Letter N) :
    Set.MapsTo (f i) (law N).support (law N).support := by
  intro z hz
  have hb := attractor_subset N (law_support_subset N hz)
  rw [Measure.mem_support_iff_forall] at hz ⊢
  intro V hv
  obtain ⟨S, hs, ho, h⟩ := mem_nhds_iff.mp hv
  have hp := hz _ ((f_hasDerivAt i hb).continuousAt.preimage_mem_nhds (ho.mem_nhds h))
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [law_stationary_apply N ho.measurableSet]
  apply ENNReal.mul_pos (weight_pos N).ne'
  exact (hp.trans_le (Finset.single_le_sum_of_canonicallyOrdered
    (f := fun j : Letter N => law N (f j ⁻¹' S)) (Finset.mem_univ i))).ne'

theorem law_support (N : ℕ) [NeZero N] : (law N).support = attractor N := by
  apply Set.Subset.antisymm (law_support_subset N)
  have hne : law N ≠ 0 := by
    intro h
    have hp := law_attractor N
    simp [h] at hp
  exact (attractor_invEq N).minimal (attractor_subset N)
    ((law_support_subset N).trans (attractor_subset N))
    (Measure.nonempty_support hne) support_mapsTo Measure.isClosed_support

end
end TwoLines
