import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Finite interval duality for real trigonometric sums

An indexed family of real frequencies is allowed. Taking the index type to be a
finite set of positive reals specializes the result to distinct frequencies.
Symmetry reduces the number of moment coordinates to the number of indices.
-/

noncomputable section

open Set

namespace TrigonometricGaps.Dual

variable {ι : Type*} [Fintype ι]

/-- The closed interval of length `L` centred at the origin, for `L ≥ 0`. -/
def interval (L : ℝ) : Set ℝ := Icc (-(L / 2)) (L / 2)

/-- The full real polynomial, with both sine and cosine coefficients. -/
def trig (freq a b : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (a i * Real.cos (2 * Real.pi * freq i * x) +
         b i * Real.sin (2 * Real.pi * freq i * x))

/-- Strict positivity on the full closed interval. -/
def Positive (freq : ι → ℝ) (L : ℝ) : Prop :=
  ∃ a b, ∀ x ∈ interval L, 0 < trig freq a b x

/-- A nonnegative quadrature on the half interval with at most `m + 1` nodes.
The weights may vanish, and a node can be repeated. -/
def Certificate (freq : ι → ℝ) (L : ℝ) : Prop :=
  ∃ x w : Fin (Fintype.card ι + 1) → ℝ,
    (∀ j, x j ∈ Icc 0 (L / 2)) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    ∀ i, (∑ j, w j * Real.cos (2 * Real.pi * freq i * x j)) = 0

/-- A strict witness can be replaced by its even part. -/
theorem positive_iff_even {freq : ι → ℝ} {L : ℝ} :
    Positive freq L ↔
      ∃ a : ι → ℝ, ∀ x ∈ interval L, 0 < ∑ i, a i * Real.cos (2 * Real.pi * freq i * x) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, fun x hx => ?_⟩
    have hneg : -x ∈ interval L := ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩
    have heq : trig freq a b x + trig freq a b (-x) =
        2 * ∑ i, a i * Real.cos (2 * Real.pi * freq i * x) := by
      unfold trig
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_neg, Real.cos_neg, Real.sin_neg]
      ring
    have hpos := add_pos (h x hx) (h (-x) hneg)
    rw [heq] at hpos
    exact pos_of_mul_pos_right hpos (by norm_num)
  · rintro ⟨a, h⟩
    exact ⟨a, 0, fun x hx => by simpa [trig] using h x hx⟩

/-- Convex combinations of a parametrized set occupy a fixed compact parameter
space when the parameter space is compact. The proof pads only with zero weights. -/
private theorem hull_eq_range {X : Type*} [Nonempty X] (v : X → (ι → ℝ)) :
    convexHull ℝ (range v) =
      range (fun p : (Fin (Fintype.card ι + 1) → X) ×
          stdSimplex ℝ (Fin (Fintype.card ι + 1)) =>
        ∑ j, p.2.val j • v (p.1 j)) := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨β, fβ, z, w, hz, ha, hw, hsum, heq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hy
    have hcard : Fintype.card β ≤ Fintype.card (Fin (Fintype.card ι + 1)) := by
      rw [Fintype.card_fin, ← Module.finrank_pi ℝ (ι := ι)]
      exact ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    choose x hx using fun i => hz (mem_range_self i)
    let x' := Function.extend e x (fun _ => Classical.arbitrary X)
    let w' := Function.extend e w (fun _ => 0)
    have hw' : ∀ j ∉ range e, w' j = 0 := fun j h => Function.extend_apply' _ _ j h
    have hwe (i) : w' (e i) = w i := e.injective.extend_apply _ _ _
    have hx' (i) : x' (e i) = x i := e.injective.extend_apply _ _ _
    have hnonneg (j) : 0 ≤ w' j := by
      by_cases h : j ∈ range e
      · obtain ⟨i, rfl⟩ := h
        rw [hwe]
        exact (hw i).le
      · exact (hw' j h).ge
    have hsum' : ∑ j, w' j = 1 :=
      (Fintype.sum_of_injective e e.injective w w' hw' (fun i => (hwe i).symm)).symm.trans hsum
    refine ⟨⟨x', ⟨w', hnonneg, hsum'⟩⟩, ?_⟩
    change ∑ j, w' j • v (x' j) = y
    rw [← heq]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      rw [hw' j hj, zero_smul]
    · intro i
      rw [hwe, hx', hx]
  · rintro ⟨⟨x, w⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype w.val (fun i => v (x i))
      w.property.1 w.property.2 (fun i => mem_range_self _) rfl

/-- The cosine moment map used in the separation argument. -/
private def moments (freq : ι → ℝ) {L : ℝ} (x : Icc 0 (L / 2)) : ι → ℝ :=
  fun i => Real.cos (2 * Real.pi * freq i * x.val)

private theorem compact_hull (freq : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IsCompact (convexHull ℝ (range (moments freq (L := L)))) := by
  letI : Nonempty (Icc (0 : ℝ) (L / 2)) := ⟨⟨0, le_rfl, div_nonneg hL (by norm_num)⟩⟩
  rw [hull_eq_range]
  apply isCompact_range
  apply continuous_pi
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moments]
  apply continuous_finset_sum
  intro j _
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).mul
    ((Real.continuous_cos).comp (continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst))))

private theorem certificate_of_mem_hull {freq : ι → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : 0 ∈ convexHull ℝ (range (moments freq (L := L)))) :
    Certificate freq L := by
  letI : Nonempty (Icc (0 : ℝ) (L / 2)) := ⟨⟨0, le_rfl, div_nonneg hL (by norm_num)⟩⟩
  rw [hull_eq_range] at h
  obtain ⟨⟨x, w⟩, heq⟩ := h
  refine ⟨fun j => (x j).val, w.val, fun j => (x j).property, w.property.1, w.property.2, ?_⟩
  intro i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moments, Pi.zero_apply] using
    congrFun heq i

private theorem positive_of_not_mem_hull {freq : ι → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : 0 ∉ convexHull ℝ (range (moments freq (L := L)))) :
    Positive freq L := by
  classical
  obtain ⟨f, u, hzero, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull _ _) (compact_hull freq hL).isClosed h
  rw [map_zero] at hzero
  let a : ι → ℝ := fun i => f (Pi.single i (1 : ℝ))
  have repr (y : ι → ℝ) : f y = ∑ i, a i * y i := by
    have hsum : (∑ i, y i • (Pi.single i 1 : ι → ℝ)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      f y = f (∑ i, y i • (Pi.single i 1 : ι → ℝ)) := congrArg f hsum.symm
      _ = _ := by simp [map_sum, a, mul_comm]
  refine positive_iff_even.mpr ⟨a, ?_⟩
  intro x hx
  let t : Icc (0 : ℝ) (L / 2) := ⟨|x|, abs_nonneg _, abs_le.mpr hx⟩
  have hpos := hzero.trans (hsep (moments freq t) (subset_convexHull ℝ _ (mem_range_self t)))
  rw [repr] at hpos
  have heq (i) : moments freq t i = Real.cos (2 * Real.pi * freq i * x) := by
    change Real.cos (2 * Real.pi * freq i * |x|) = _
    rcases le_total 0 x with hx' | hx'
    · rw [abs_of_nonneg hx']
    · rw [abs_of_nonpos hx', mul_neg, Real.cos_neg]
  simpa only [heq] using hpos

theorem Certificate.not_positive {freq : ι → ℝ} {L : ℝ} (h : Certificate freq L) :
    ¬ Positive freq L := by
  obtain ⟨x, w, hx, hw, hsum, hzero⟩ := h
  intro hp
  obtain ⟨a, ha⟩ := positive_iff_even.mp hp
  have hpos (j) : 0 < ∑ i, a i * Real.cos (2 * Real.pi * freq i * x j) := by
    have hj := hx j
    exact ha (x j) ⟨by linarith [hj.1, hj.2], hj.2⟩
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! hnone
    have hle : ∑ j, w j ≤ 0 := Finset.sum_nonpos fun j _ => hnone j
    linarith
  have hgt : 0 < ∑ j, w j * ∑ i, a i * Real.cos (2 * Real.pi * freq i * x j) :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hw k) (hpos k).le)
      ⟨j, Finset.mem_univ j, mul_pos hj (hpos j)⟩
  simp_rw [Finset.mul_sum] at hgt
  rw [Finset.sum_comm] at hgt
  have heq (i) : (∑ j, w j * (a i * Real.cos (2 * Real.pi * freq i * x j))) = 0 := by
    simp_rw [mul_left_comm (w _) (a i), ← Finset.mul_sum, hzero, mul_zero]
  simp only [heq, Finset.sum_const_zero, lt_self_iff_false] at hgt

/-- The finite alternative, with no separation or closedness hypothesis. -/
theorem not_positive_iff_certificate {freq : ι → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    ¬ Positive freq L ↔ Certificate freq L := by
  constructor
  · intro h
    apply certificate_of_mem_hull hL
    by_contra hmiss
    exact h (positive_of_not_mem_hull hL hmiss)
  · exact Certificate.not_positive

/-! ## The threshold length -/

/-- A strict witness remains valid on all shorter nonnegative intervals. -/
theorem Positive.mono {freq : ι → ℝ} {L K : ℝ} (h : Positive freq L)
    (hKL : K ≤ L) : Positive freq K := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, fun x hx => hab x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- Strict positivity on the closed interval has room at both endpoints. -/
theorem Positive.extend {freq : ι → ℝ} {L : ℝ} (h : Positive freq L)
    (hL : 0 ≤ L) : ∃ K, L < K ∧ Positive freq K := by
  obtain ⟨a, b, hab⟩ := h
  have hc : Continuous (trig freq a b) := by
    unfold trig
    apply continuous_finset_sum
    intro i _
    fun_prop
  have ho : IsOpen {x | 0 < trig freq a b x} := isOpen_lt continuous_const hc
  obtain ⟨r, hr, hleft⟩ := Metric.isOpen_iff.mp ho (-(L / 2))
    (hab _ ⟨le_rfl, by linarith⟩)
  obtain ⟨s, hs, hright⟩ := Metric.isOpen_iff.mp ho (L / 2)
    (hab _ ⟨by linarith, le_rfl⟩)
  refine ⟨L + min r s, lt_add_of_pos_right _ (lt_min hr hs), a, b, ?_⟩
  intro x hx
  rcases lt_or_ge x (-(L / 2)) with hxl | hxl
  · apply hleft
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, min_le_left r s]
  rcases le_or_gt x (L / 2) with hxr | hxr
  · exact hab x ⟨hxl, hxr⟩
  · apply hright
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.2, min_le_right r s]

/-- A single allowed cosine gives all strictly shorter lengths. -/
theorem positive_of_lt_half_period {freq : ι → ℝ} {L : ℝ} (i : ι)
    (hi : 0 < freq i) (hL : L < 1 / (2 * freq i)) : Positive freq L := by
  classical
  refine positive_iff_even.mpr ⟨fun j => if j = i then 1 else 0, ?_⟩
  intro x hx
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Real.cos_pos_of_mem_Ioo
  have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * freq i)).mp hL
  have hp := mul_lt_mul_of_pos_left hmul Real.pi_pos
  have hk : 0 < 2 * Real.pi * freq i := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 hk.le]
  · linarith [mul_le_mul_of_nonneg_left hx.2 hk.le]

omit [Fintype ι] in
/-- Averaging the two translates by opposite quarter periods removes one
frequency exactly. Induction spends the corresponding half period of length. -/
private theorem eliminate (freq : ι → ℝ) (hf : ∀ i, 0 < freq i) (s : Finset ι) :
    ∀ a : ι → ℝ, ¬ ∀ x ∈ interval (∑ i ∈ s, 1 / (2 * freq i)),
      0 < ∑ i ∈ s, a i * Real.cos (2 * Real.pi * freq i * x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a h
    have hzero := h 0 (by simp [interval])
    simp at hzero
  | @insert i s hi ih =>
    intro a h
    let d := 1 / (4 * freq i)
    have hfi := hf i
    have hd : 0 < d := by
      unfold d
      positivity
    have hd' : 1 / (2 * freq i) = 2 * d := by
      unfold d
      ring
    have hphase : 2 * Real.pi * freq i * d = Real.pi / 2 := by
      unfold d
      field_simp
      norm_num
    let a' := fun j => a j * Real.cos (2 * Real.pi * freq j * d)
    have hzero : a' i = 0 := by simp [a', hphase, Real.cos_pi_div_two]
    rw [Finset.sum_insert hi, hd'] at h
    apply ih a'
    intro x hx
    have hboth := add_pos
      (h (x + d) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (h (x - d) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hpair (j : ι) :
        a j * Real.cos (2 * Real.pi * freq j * (x + d)) +
        a j * Real.cos (2 * Real.pi * freq j * (x - d)) =
        2 * (a' j * Real.cos (2 * Real.pi * freq j * x)) := by
      unfold a'
      rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
      ring
    rw [← Finset.sum_add_distrib] at hboth
    simp_rw [hpair] at hboth
    rw [← Finset.mul_sum, Finset.sum_insert hi, hzero, zero_mul, zero_add] at hboth
    exact pos_of_mul_pos_right hboth (by norm_num)

/-- In particular, the set of admissible dual lengths is nonempty. -/
theorem certificate_sum_half_periods {freq : ι → ℝ} (hf : ∀ i, 0 < freq i) :
    Certificate freq (∑ i, 1 / (2 * freq i)) := by
  have hsize : 0 ≤ ∑ i, 1 / (2 * freq i) :=
    Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (mul_nonneg (by norm_num) (hf i).le)
  apply (not_positive_iff_certificate hsize).mp
  intro hp
  obtain ⟨a, ha⟩ := positive_iff_even.mp hp
  exact eliminate freq hf Finset.univ a ha

/-- Lengths admitting a strict witness. -/
def positiveLengths (freq : ι → ℝ) : Set ℝ := {L | 0 ≤ L ∧ Positive freq L}

/-- Lengths admitting the finite certificate. -/
def dualLengths (freq : ι → ℝ) : Set ℝ := {L | 0 ≤ L ∧ Certificate freq L}

/-- Supremum over all admissible lengths, with no prior cutoff at one. -/
def M (freq : ι → ℝ) : ℝ := sSup (positiveLengths freq)

variable [Nonempty ι] {freq : ι → ℝ}

theorem isLUB_positiveLengths (hf : ∀ i, 0 < freq i) :
    IsLUB (positiveLengths freq) (M freq) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hnone := (certificate_sum_half_periods hf).not_positive
  refine isLUB_csSup ⟨0, le_rfl, positive_of_lt_half_period i (hf i) ?_⟩
    ⟨∑ j, 1 / (2 * freq j), ?_⟩
  · have hi := hf i
    positivity
  · intro L hL
    exact le_of_not_gt fun h => hnone (hL.2.mono h.le)

/-- Strict positivity stops exactly at the threshold. -/
theorem positive_iff_lt_M (hf : ∀ i, 0 < freq i) {L : ℝ} (hL : 0 ≤ L) :
    Positive freq L ↔ L < M freq := by
  have hM := isLUB_positiveLengths hf
  constructor
  · intro hp
    obtain ⟨K, hK, hk⟩ := hp.extend hL
    exact hK.trans_le (hM.1 ⟨hL.trans hK.le, hk⟩)
  · intro h
    by_contra hp
    apply h.not_ge
    apply hM.2
    intro K hK
    exact le_of_not_gt fun hlt => hp (hK.2.mono hlt.le)

theorem certificate_iff_M_le (hf : ∀ i, 0 < freq i) {L : ℝ} (hL : 0 ≤ L) :
    Certificate freq L ↔ M freq ≤ L := by
  rw [← not_positive_iff_certificate hL, positive_iff_lt_M hf hL, not_lt]

theorem M_pos (hf : ∀ i, 0 < freq i) : 0 < M freq := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := hf i
  exact (positive_iff_lt_M hf le_rfl).mp (positive_of_lt_half_period i hi (by positivity))

/-- A shortest dual interval exists at the supremum, with at most `m+1` nodes
on its positive half. The assumptions are only positivity and nonemptiness. -/
theorem isLeast_dualLengths (hf : ∀ i, 0 < freq i) :
    IsLeast (dualLengths freq) (M freq) := by
  have hm := (M_pos hf).le
  exact ⟨⟨hm, (certificate_iff_M_le hf hm).mpr le_rfl⟩,
    fun _ h => (certificate_iff_M_le hf h.1).mp h.2⟩

theorem sSup_eq_sInf (hf : ∀ i, 0 < freq i) :
    sSup (positiveLengths freq) = sInf (dualLengths freq) :=
  (isLeast_dualLengths hf).csInf_eq.symm

theorem half_period_bounds (hf : ∀ i, 0 < freq i) (i : ι) :
    1 / (2 * freq i) ≤ M freq ∧ M freq ≤ ∑ j, 1 / (2 * freq j) := by
  constructor
  · exact le_of_not_gt fun h =>
      (isLeast_dualLengths hf).1.2.not_positive (positive_of_lt_half_period i (hf i) h)
  · exact (isLeast_dualLengths hf).2
      ⟨Finset.sum_nonneg fun j _ => div_nonneg zero_le_one
        (mul_nonneg (by norm_num) (hf j).le), certificate_sum_half_periods hf⟩

end TrigonometricGaps.Dual
