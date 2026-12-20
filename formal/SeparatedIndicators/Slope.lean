import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Secants of the power function control the incremental cost of putting
one layer into an already occupied label. All orders q > 1 are real.
-/

noncomputable section
namespace SeparatedIndicators

structure Layer where
  h : ℝ
  m : ℝ
  pos_h : 0 < h
  pos_m : 0 < m

def charge (a : Layer) := a.h * a.m

def price (q : ℝ) (a : Layer) := a.h^(q-1) * a.m^q

def merge (a b : Layer) : Layer :=
  ⟨b.h,a.m+b.m,b.pos_h,add_pos a.pos_m b.pos_m⟩

def safe (q : ℝ) (a b : Layer) :=
  price q (merge a b) ≤ price q a + price q b

def sec (q x y : ℝ) := (y^q - x^q)/(y-x)

variable {q : ℝ}

theorem charge_pos (a : Layer) : 0 < charge a := mul_pos a.pos_h a.pos_m

theorem charge_lt (a b : Layer) : charge b < charge (merge a b) := by
  change b.h*b.m < b.h*(a.m+b.m)
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ a.pos_m) b.pos_h

theorem price_eq (a : Layer) (q : ℝ) : price q a = (charge a)^q/a.h := by
  rw [price,charge,Real.mul_rpow a.pos_h.le a.pos_m.le,Real.rpow_sub_one a.pos_h.ne']
  ring

theorem incremental (a b : Layer) (q : ℝ) :
    price q (merge a b) - price q b =
      a.m * sec q (charge b) (charge (merge a b)) := by
  have hb := b.pos_h
  have ha := a.pos_m
  rw [price_eq,price_eq,sec]
  rw [show charge (merge a b) - charge b = b.h*a.m from by
    change b.h*(a.m+b.m)-b.h*b.m = b.h*a.m
    ring]
  change _ / b.h - _ / b.h = _
  field_simp

theorem single (a : Layer) (q : ℝ) : price q a = a.m*(charge a)^(q-1) := by
  rw [price_eq,Real.rpow_sub_one (charge_pos a).ne']
  change (a.h*a.m)^q/a.h = a.m*((a.h*a.m)^q/(a.h*a.m))
  have hm := a.pos_m
  have hh := a.pos_h
  field_simp

theorem secant_high (hq : 1 < q) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y^(q-1) < sec q x y := by
  have hy := hx.trans hxy
  have h := (strictConvexOn_rpow hq).secant_strict_mono_aux3
    (Set.self_mem_Ici (a := (0:ℝ))) (Set.mem_Ici.mpr hy.le) hx hxy
  rw [sec,Real.rpow_sub_one hy.ne']
  simpa only [Real.zero_rpow (zero_lt_one.trans hq).ne',sub_zero] using h

theorem secant_strict (hq : 1 < q) {x y X Y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hxX : x < X) (hyY : y < Y) (hXY : X < Y) :
    sec q x y < sec q X Y := by
  have hf := strictConvexOn_rpow hq
  have hx' := Set.mem_Ici.mpr hx.le
  have hy' := Set.mem_Ici.mpr ((hx.trans hxy).trans hyY).le
  exact (hf.secant_strict_mono_aux2 hx' hy' hxy hyY).trans
    (hf.secant_strict_mono_aux3 hx' hy' hxX hXY)

theorem safe_charge (hq : 1 < q) {a b : Layer} (hs : safe q a b) :
    charge (merge a b) < charge a := by
  have hh : price q (merge a b) - price q b ≤ price q a := sub_le_iff_le_add.mpr hs
  rw [incremental,single a] at hh
  have hu := (secant_high hq (charge_pos b) (charge_lt a b)).trans_le
    (le_of_mul_le_mul_left hh a.pos_m)
  exact (Real.rpow_lt_rpow_iff (charge_pos _).le (charge_pos _).le (sub_pos.mpr hq)).mp hu

theorem safe_height (hq : 1 < q) {a b : Layer} (hs : safe q a b) : b.h < a.h := by
  have hl : b.h*a.m < b.h*(a.m+b.m) :=
    mul_lt_mul_of_pos_left (lt_add_of_pos_right _ b.pos_m) b.pos_h
  exact lt_of_mul_lt_mul_right (hl.trans (safe_charge hq hs)) a.pos_m.le

theorem strict_after (hq : 1 < q) (a : Layer) {b c : Layer}
    (hc : charge c < charge b) (hh : c.h < b.h) :
    price q (merge a c) - price q c < price q (merge a b) - price q b := by
  rw [incremental,incremental]
  apply mul_lt_mul_of_pos_left _ a.pos_m
  have hy : charge (merge a c) < charge (merge a b) := by
    change c.h*(a.m+c.m) < b.h*(a.m+b.m)
    unfold charge at hc
    rw [mul_add,mul_add]
    exact add_lt_add (mul_lt_mul_of_pos_right hh a.pos_m) hc
  exact secant_strict hq (charge_pos c) (charge_lt a c) hc hy (charge_lt a b)

end SeparatedIndicators
