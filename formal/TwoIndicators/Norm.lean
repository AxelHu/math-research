import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FinCases

/-!
The positive quadrant of the real ℓᵖ unit circle. We use the unscaled
power sum to describe the constraints and its p-th root as a support
function. The exposing vector is explicit, including its coordinate ratio.
-/

noncomputable section
namespace TwoIndicators

variable {p q a b x y : ℝ}

def gauge (p x y : ℝ) : ℝ := (x ^ p + y ^ p) ^ p⁻¹

def face (p x y : ℝ) : ℝ := (x / gauge p x y) ^ (p - 1)

def Arc (q x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ x ^ q + y ^ q = 1

theorem gauge_nonneg (p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ gauge p x y := by
  unfold gauge
  positivity

theorem gauge_pos (p : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < gauge p x y := by
  unfold gauge
  positivity

theorem gauge_comm (p x y : ℝ) : gauge p x y = gauge p y x := by
  rw [gauge, gauge, add_comm]

theorem gauge_pow (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (gauge p x y) ^ p = x ^ p + y ^ p := by
  exact Real.rpow_inv_rpow (by positivity) hp.ne'

theorem gauge_mul (p : ℝ) (hp : 0 < p) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gauge p (a * x) (a * y) = a * gauge p x y := by
  unfold gauge
  rw [Real.mul_rpow ha hx, Real.mul_rpow ha hy, ← mul_add,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv ha hp.ne']

theorem two_holder (hpq : p.HolderConjugate q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x + b * y ≤ gauge p a b * gauge q x y := by
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin 2))
    (f := ![a,b]) (g := ![x,y]) hpq
    (by intro i _; fin_cases i <;> simp [ha, hb])
    (by intro i _; fin_cases i <;> simp [hx, hy])
  simpa [Fin.sum_univ_two, gauge, one_div] using hh

theorem two_holder_unit (hpq : p.HolderConjugate q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ^ q + y ^ q ≤ 1) :
    a * x + b * y ≤ gauge p a b := by
  have hg : gauge q x y ≤ 1 :=
    Real.rpow_le_one (by positivity) hu hpq.symm.inv_nonneg
  exact (two_holder hpq ha hb hx hy).trans
    (mul_le_of_le_one_right (gauge_nonneg p ha hb) hg)

theorem Arc.gauge_eq (h : Arc q x y) : gauge q x y = 1 := by
  rw [gauge, h.2.2, Real.one_rpow]

theorem Arc.swap (h : Arc q x y) : Arc q y x :=
  ⟨h.2.1, h.1, (add_comm _ _).trans h.2.2⟩

theorem Arc.left_lt (h : Arc q x y) (hq : 1 < q) : x < 1 := by
  have hy : 0 < y ^ q := Real.rpow_pos_of_pos h.2.1 _
  by_contra! h'
  have hx := Real.one_le_rpow h' (show 0 ≤ q by linarith)
  linarith [h.2.2]

theorem Arc.sum_gt (h : Arc q x y) (hq : 1 < q) : 1 < x + y := by
  have hx := Real.rpow_lt_self_of_lt_one h.1 (h.left_lt hq) hq
  have hy := Real.rpow_lt_self_of_lt_one h.2.1 (h.swap.left_lt hq) hq
  linarith [h.2.2]

theorem face_pow (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) :
    face p a b ^ q = a ^ p / (a ^ p + b ^ p) := by
  have hg := gauge_pos p ha hb
  rw [face, ← Real.rpow_mul (div_pos ha hg).le, hpq.sub_one_mul_conj,
    Real.div_rpow ha.le hg.le, gauge_pow hpq.pos ha.le hb.le]

theorem face_arc (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) :
    Arc q (face p a b) (face p b a) := by
  refine ⟨Real.rpow_pos_of_pos (div_pos ha (gauge_pos p ha hb)) _,
    Real.rpow_pos_of_pos (div_pos hb (gauge_pos p hb ha)) _, ?_⟩
  rw [face_pow hpq ha hb, face_pow hpq hb ha, add_comm (b ^ p) (a ^ p),
    ← add_div, div_self (by positivity)]

theorem face_support (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) :
    a * face p a b + b * face p b a = gauge p a b := by
  have h := face_arc hpq ha hb
  have id (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      u * face p u v = gauge p u v * face p u v ^ q := by
    have hpos := gauge_pos p hu hv
    have hpow : face p u v ^ q = (u / gauge p u v) ^ p := by
      rw [face, ← Real.rpow_mul (div_pos hu hpos).le, hpq.sub_one_mul_conj]
    have hr := Real.rpow_add_one (div_pos hu hpos).ne' (p - 1)
    rw [sub_add_cancel] at hr
    rw [hpow, hr, face]
    field_simp
  rw [id a b ha hb, id b a hb ha, gauge_comm p b a, ← mul_add, h.2.2, mul_one]

theorem face_slope (p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    face p b a / face p a b = (b / a) ^ (p - 1) := by
  have hg := gauge_pos p ha hb
  rw [face, face, gauge_comm p b a,
    ← Real.div_rpow (div_pos hb hg).le (div_pos ha hg).le]
  congr 1
  field_simp

theorem Arc.anti {u v : ℝ} (h : Arc q x y) (h' : Arc q u v) (hq : 0 < q)
    (hxu : x ≤ u) : v ≤ y := by
  have hpow := Real.rpow_le_rpow h.1.le hxu hq.le
  exact (Real.rpow_le_rpow_iff h'.2.1.le h.2.1.le hq).mp (by linarith [h.2.2, h'.2.2])

theorem Arc.ordered {u v : ℝ} (h : Arc q x y) (h' : Arc q u v) (hq : 0 < q)
    (hslope : y / x < v / u) : u < x ∧ y < v := by
  have hs := (div_lt_div_iff₀ h.1 h'.1).mp hslope
  constructor
  · by_contra! hl
    exact hs.not_ge (mul_le_mul (h.anti h' hq hl) hl h.1.le h.2.1.le)
  · by_contra! hl
    exact hs.not_ge (mul_le_mul hl (h'.swap.anti h.swap hq hl) h.1.le h.2.1.le)

/-- Two positive weights raised to the inverse p form a unit pair. -/
theorem weights_arc (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (h : x+y = 1) :
    Arc p (x ^ p⁻¹) (y ^ p⁻¹) := by
  refine ⟨by positivity, by positivity, ?_⟩
  rwa [Real.rpow_inv_rpow hx.le hp.ne', Real.rpow_inv_rpow hy.le hp.ne']

end TwoIndicators
