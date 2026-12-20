import SharpRemainder.SmallArgument
import SharpRemainder.Transition

/-! A largest atom, a finite list of other atoms, and any diffuse part. -/

noncomputable section
namespace SharpRemainder.Law

structure State where
  a : ℝ
  ζ : ℝ
  xs : List ℝ
  ha : 0 < a
  hz : 0 ≤ ζ
  atoms : bound a xs
  legal : a + total ζ xs ≤ 1

namespace State

variable (x : State)

def b := total x.ζ x.xs
def r := x.a + x.b
def lam := 1-x.b
def e := pair x.ζ x.xs
def f := triple x.ζ x.xs
def g := fourth x.ζ x.xs
def H := gen (-1/x.a) x.ζ x.xs
def u := 1/x.lam
def w := x.lam * gen x.u x.ζ x.xs - 1

theorem b_nn : 0 ≤ x.b := total_nn x.hz x.atoms
theorem e_nn : 0 ≤ x.e := pair_nn x.hz x.atoms
theorem f_nn : 0 ≤ x.f := triple_nn x.hz x.atoms
theorem g_nn : 0 ≤ x.g := fourth_nn x.hz x.atoms
theorem a_lam : x.a ≤ x.lam := by
  unfold lam b
  linarith [x.legal]

theorem lam_pos : 0 < x.lam := x.ha.trans_le x.a_lam
theorem u_pos : 0 < x.u := one_div_pos.mpr x.lam_pos
theorem lam_mul : x.lam*x.u = 1 := by
  unfold u
  field_simp [x.lam_pos.ne']

theorem etrip : (x.b-2*x.a)*x.e ≤ 3*x.f :=
  le_three_triple x.ha.le x.hz x.atoms

def data : Data where
  a := x.a
  s := x.b/x.a
  H := x.H
  E := x.e/x.a^2
  F := x.f/x.a^3
  G := x.g/x.a^4
  ha := x.ha
  hs := div_nonneg x.b_nn x.ha.le
  hH := (gen_neg_at_leader x.ha x.hz x.atoms).1
  hH' := (gen_neg_at_leader x.ha x.hz x.atoms).2.1
  hE := div_nonneg x.e_nn (sq_nonneg _)
  hE' := by
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right two_pair_le (sq_nonneg _)
  hF := div_nonneg x.f_nn (pow_nonneg x.ha.le _)
  hG := div_nonneg x.g_nn (pow_nonneg x.ha.le _)
  htriple := by
    have hp := x.ha
    field_simp
    linarith [x.etrip]
  hfirst := (gen_neg_at_leader x.ha x.hz x.atoms).2.2

theorem data_a : x.data.a = x.a := rfl
theorem data_H : x.data.H = x.H := rfl
theorem data_b : x.data.b = x.b := by
  change x.a * (x.b/x.a) = _
  field_simp [x.ha.ne']

theorem data_r : x.data.r = x.r := by rw [Data.r, data_a, data_b]; rfl

theorem data_e : x.data.e = x.e := by
  change x.a^2 * (x.e/x.a^2) = _
  field_simp [x.ha.ne']

theorem data_f : x.data.f = x.f := by
  change x.a^3 * (x.f/x.a^3) = _
  field_simp [x.ha.ne']

theorem data_g : x.data.g = x.g := by
  change x.a^4 * (x.g/x.a^4) = _
  field_simp [x.ha.ne']

end State
end SharpRemainder.Law
