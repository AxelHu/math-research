import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A continuous critical step

The number of nonroot states will be denoted by n. The polynomial
below clears the denominator of the recurrence, including its
continuous endpoint at r = 1. At a fixed prefix norm s the relevant
root lies in [1-r,1].
-/

open Set Classical
noncomputable section

namespace CommonExtrema

def parameters : Set ℝ := Icc (1 / 2) 1

def equation (r s x : ℝ) : ℝ :=
  x * (r ^ 2 - (1 - x) ^ 2) - 2 * r * s * (1 - x)

theorem equation_strict {r s : ℝ} (hr : r ∈ parameters) (hs : 0 ≤ s) :
    StrictMonoOn (equation r s) (Icc (1 - r) 1) := by
  intro x hx y hy hxy
  have hr0 : 0 < r := by linarith [hr.1]
  have hx0 : 0 ≤ x := by linarith [hx.1, hr.2]
  have hypos : 0 < r ^ 2 - (1 - y) ^ 2 := by
    nlinarith [mul_pos (show 0 < r - (1 - y) by linarith [hx.1])
      (show 0 < r + (1 - y) by linarith [hy.2])]
  have hmono : (1 - y) ^ 2 ≤ (1 - x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le)
      (show 0 ≤ 2 - x - y by linarith [hy.2])]
  unfold equation
  have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hmono (r^2)) hx0)
    (mul_lt_mul_of_pos_right hxy hypos)
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hxy.le 1)
    (show 0 ≤ 2*r*s by positivity)
  linarith only [h1,h2]

theorem step_exists {r s : ℝ} (hr : r ∈ parameters) (hs : 0 ≤ s) :
    ∃ x ∈ Icc (1 - r) 1, equation r s x = 0 := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hc : Continuous (equation r s) := by
    unfold equation
    fun_prop
  apply intermediate_value_Icc (show 1 - r ≤ 1 by linarith) hc.continuousOn
  constructor
  · have he : equation r s (1 - r) = -(2 * r ^ 2 * s) := by unfold equation; ring
    rw [he]
    exact neg_nonpos.mpr (by positivity)
  · simp [equation, sq_nonneg]

def step (r s : ℝ) : ℝ :=
  if h : r ∈ parameters ∧ 0 ≤ s then (step_exists h.1 h.2).choose else 0

theorem step_spec {r s : ℝ} (hr : r ∈ parameters) (hs : 0 ≤ s) :
    step r s ∈ Icc (1 - r) 1 ∧ equation r s (step r s) = 0 := by
  unfold step
  rw [dif_pos (show r ∈ parameters ∧ 0 ≤ s from ⟨hr, hs⟩)]
  exact (step_exists hr hs).choose_spec

theorem step_unique {r s x : ℝ} (hr : r ∈ parameters) (hs : 0 ≤ s)
    (hx : x ∈ Icc (1 - r) 1) (he : equation r s x = 0) : step r s = x :=
  (equation_strict hr hs).injOn (step_spec hr hs).1 hx ((step_spec hr hs).2.trans he.symm)

theorem step_zero {r : ℝ} (hr : r ∈ parameters) : step r 0 = 1 - r := by
  apply step_unique hr le_rfl
  · exact ⟨le_rfl, by linarith [hr.1]⟩
  · unfold equation
    ring

/-- Project a closed graph with second coordinate in the compact unit interval. -/
theorem step_continuous {s : ℝ → ℝ} (hs : ContinuousOn s parameters)
    (h0 : ∀ r ∈ parameters, 0 ≤ s r) :
    ContinuousOn (fun r => step r (s r)) parameters := by
  rw [continuousOn_iff_continuous_restrict] at hs ⊢
  rw [continuous_iff_isClosed]
  intro t ht
  let X := ↥parameters
  let Y := ↥(Icc (0 : ℝ) 1)
  let a : X × Y → ℝ := fun z => z.1.val
  let b : X × Y → ℝ := fun z => z.2.val
  have ha : Continuous a := continuous_subtype_val.comp continuous_fst
  have hb : Continuous b := continuous_subtype_val.comp continuous_snd
  have hc : Continuous (fun z => s (a z)) := hs.comp continuous_fst
  have he : Continuous (fun z => equation (a z) (s (a z)) (b z)) := by
    unfold equation
    exact (hb.mul ((ha.pow 2).sub ((continuous_const.sub hb).pow 2))).sub
      (((continuous_const.mul ha).mul hc).mul (continuous_const.sub hb))
  let K := {z : X × Y | 1 - a z ≤ b z} ∩
    {z | equation (a z) (s (a z)) (b z) = 0} ∩ b ⁻¹' t
  have hK : IsClosed K := ((isClosed_le (continuous_const.sub ha) hb).inter
    (isClosed_eq he continuous_const)).inter (ht.preimage hb)
  have heq : parameters.restrict (fun r => step r (s r)) ⁻¹' t = Prod.fst '' K := by
    ext r
    obtain ⟨hx, hx0⟩ := step_spec r.property (h0 r r.property)
    constructor
    · intro ht'
      let y : Y := ⟨step r (s r), le_trans (sub_nonneg.mpr r.property.2) hx.1, hx.2⟩
      exact ⟨(r, y), ⟨⟨hx.1, hx0⟩, ht'⟩, rfl⟩
    · rintro ⟨⟨r', y⟩, ⟨⟨hy, he'⟩, ht'⟩, hr'⟩
      change r' = r at hr'
      subst r'
      change step r.val (s r.val) ∈ t
      rw [step_unique r.property (h0 r r.property) ⟨hy, y.property.2⟩ he']
      exact ht'
  rw [heq]
  exact isClosedMap_fst_of_compactSpace K hK

theorem step_balance {r s : ℝ} (hr : r ∈ parameters) (hs : 0 ≤ s) :
    step r s * (1 - step r s) =
      r * (Real.sqrt (s ^ 2 + step r s ^ 2) - s) := by
  let x := step r s
  have hr0 : 0 < r := by linarith [hr.1]
  have hx : x ∈ Icc (1-r) 1 := (step_spec hr hs).1
  have hx0 : 0 ≤ x := le_trans (sub_nonneg.mpr hr.2) hx.1
  have he : equation r s x = 0 := (step_spec hr hs).2
  have hroot := Real.sq_sqrt (show 0 ≤ s ^ 2 + x ^ 2 by positivity)
  have hsquare : (x * (1-x) + r*s)^2 = (r * Real.sqrt (s^2+x^2))^2 := by
    rw [mul_pow r, hroot]
    unfold equation at he
    linarith only [congrArg (fun y => x * y) he]
  have heq : x * (1-x) + r*s = r * Real.sqrt (s^2+x^2) := by
    have hnn : 0 ≤ x * (1-x) + r*s :=
      add_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx.2)) (by positivity)
    simpa only [Real.sqrt_sq hnn, Real.sqrt_sq (show 0 ≤ r * Real.sqrt (s^2+x^2)
      by positivity)] using congrArg Real.sqrt hsquare
  change x * (1-x) = r * (Real.sqrt (s^2+x^2) - s)
  linarith

theorem step_le_of_balance {r s y : ℝ} (hr : r ∈ parameters) (hs : 0 ≤ s)
    (hy : 0 < y) (hy1 : y ≤ 1)
    (h : y * (1-y) ≤ r * (Real.sqrt (s ^ 2 + y ^ 2) - s)) :
    step r s ≤ y := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hsqrt : Real.sqrt (s^2+y^2) ≤ s+y := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hlow : 1 - r ≤ y := by
    have hmul : y * (1-y) ≤ r * y := h.trans
      (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
    nlinarith
  have ha : y * (1-y) + r*s ≤ r * Real.sqrt (s^2+y^2) := by linarith
  have hb := pow_le_pow_left₀ (add_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hy1))
    (mul_nonneg hr0.le hs)) ha 2
  rw [mul_pow r, Real.sq_sqrt (by positivity)] at hb
  have he : 0 ≤ equation r s y := by
    apply nonneg_of_mul_nonneg_left _ hy
    unfold equation
    linarith only [hb]
  by_contra! hlt
  have hl := equation_strict hr hs (show y ∈ Icc (1-r) 1 from ⟨hlow, hy1⟩)
    (step_spec hr hs).1 hlt
  exact he.not_gt (hl.trans_eq (step_spec hr hs).2)

end CommonExtrema
