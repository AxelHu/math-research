import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Rigidity of the five low-order readings

Write u for the gap, q for the tail total, l = z₂/q and t = z₃/q.
The formulas below use the unscaled data.  They determine the four
coordinates globally, even under just t ≤ ql, q > 0 and u ≥ 0.
-/
noncomputable section
namespace AtomPerturbations.Power

def a₁ (u q l : ℝ) := (5*u + 24*q - 25*l) / 120
def b₁ (u q l : ℝ) := (3*u + 39*q - 37*l) / 160
def a₂ (u q l t : ℝ) :=
  (100*t + 6*l*q - 180*l*u - 97*q^2 + 117*q*u + 15*u^2) / 1440
def b₂ (u q l t : ℝ) :=
  (444*t - 369*l*q - 387*l*u - 126*q^2 + 396*q*u - 20*u^2) / 2880
def a₃ (u q l t : ℝ) :=
  ((2100*u - 628*q)*t - 54*l^2*q - 1050*l^2*u + 483*l*q^2 + 252*l*q*u -
    735*l*u^2 + 157*q^3 - 1302*q^2*u + 651*q*u^2) / 10080

private def slope (u q l : ℝ) : ℝ := (15000*l + 10423*q + 6660*u) / 12300
private def cubicTest (u q l t : ℝ) : ℝ :=
  2840500*t - 2432250*l^2 + 517500*l*q - 1086750*l*u -
    1687786*q^2 + 872205*q*u + 3026625*u^2

private theorem cubic_sign {u q l : ℝ} (hu : 0 ≤ u) (hq : 0 < q)
    (hI : -63825*l + 63526*q + 183745*u = 0) :
    cubicTest u q l (q*l) < 0 := by
  let y := 4*l - 3*q - 8*u
  have hy : 0 ≤ y := by unfold y; linarith
  have hsum : 0 < 1216125*y^2 + 580750*y*q + 21631500*y*u +
      4299413*q^2 + 4188860*q*u + 71007000*u^2 := by positivity
  have hid : 8 * cubicTest u q l (q*l) = -(1216125*y^2 + 580750*y*q + 21631500*y*u +
      4299413*q^2 + 4188860*q*u + 71007000*u^2) := by
    unfold cubicTest y
    ring
  linarith only [hsum, hid]

/-- At matching first readings the gap, tail total and l are on one
line. Matching the next two readings forces a strictly signed cubic
difference unless the displacement vanishes. -/
private theorem symmetric_step {u q l t d e : ℝ}
    (hu : 0 ≤ u) (hq : 0 < q)
    (ht : t ≤ q*l + (110/123)*d^2)
    (ha : a₂ (u+87*d/123) (q+110*d/123) (l+d) (t+e) =
          a₂ (u-87*d/123) (q-110*d/123) (l-d) (t-e))
    (hb : b₂ (u+87*d/123) (q+110*d/123) (l+d) (t+e) =
          b₂ (u-87*d/123) (q-110*d/123) (l-d) (t-e))
    (hc : a₃ (u+87*d/123) (q+110*d/123) (l+d) (t+e) =
          a₃ (u-87*d/123) (q-110*d/123) (l-d) (t-e)) :
    d = 0 ∧ e = 0 := by
  have he : e = d * slope u q l := by
    unfold slope
    unfold a₂ at ha
    linear_combination (36 / 5) * ha
  subst e
  by_cases hd : d = 0
  · simp [hd]
  exfalso
  have hi : d * (-63825*l + 63526*q + 183745*u) = 0 := by
    unfold b₂ slope at hb
    linear_combination 1476000 * hb
  have hct : d * (cubicTest u q l t - (2840500*(110/123) + 5576223625/15129)*d^2) = 0 := by
    unfold a₃ slope at hc
    unfold cubicTest
    linear_combination 15498000 * hc
  have hn := cubic_sign hu hq ((mul_eq_zero.mp hi).resolve_left hd)
  have hz := (mul_eq_zero.mp hct).resolve_left hd
  unfold cubicTest at hn hz
  linarith only [ht, hn, hz, sq_nonneg d]

/-- Five readings suffice to determine all four low-order parameters. -/
theorem low_injective {u q l t v r k s : ℝ}
    (hu : 0 ≤ u) (hq : 0 < q) (ht : t ≤ q*l)
    (hv : 0 ≤ v) (hr : 0 < r) (hs : s ≤ r*k)
    (ha : a₁ u q l = a₁ v r k) (hb : b₁ u q l = b₁ v r k)
    (hA : a₂ u q l t = a₂ v r k s) (hB : b₂ u q l t = b₂ v r k s)
    (hC : a₃ u q l t = a₃ v r k s) :
    u = v ∧ q = r ∧ l = k ∧ t = s := by
  unfold a₁ at ha
  unfold b₁ at hb
  obtain ⟨U,Q,L,T,d,e, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :
      ∃ U Q L T d e : ℝ,
        u = U+87*d/123 ∧ v = U-87*d/123 ∧ q = Q+110*d/123 ∧ r = Q-110*d/123 ∧
        l = L+d ∧ k = L-d ∧ t = T+e ∧ s = T-e := by
    refine ⟨(u+v)/2, (q+r)/2, (l+k)/2, (t+s)/2, (l-k)/2, (t-s)/2, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb]
  have hmean : T ≤ Q*L + (110/123)*d^2 := by linarith only [ht, hs]
  obtain ⟨rfl, rfl⟩ := symmetric_step (by linarith only [hu,hv])
    (by linarith only [hq,hr]) hmean hA hB hC
  simp

end AtomPerturbations.Power
