import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exclusion of small common roots for the two gate polynomials

Section 10 of *Rare gates and entropy transitions on very large Boolean blocks*.
We work first with the two gate ratios on the punctured unit disk, and then with
their simultaneous polynomial equations. No assumption on the argument of a root
is made. The norm estimate retains a quantitative positive remainder.
-/

noncomputable section

open scoped ComplexConjugate

namespace RareGates

/-- The first ratio A in the separation argument. -/
def gateA (z : ℂ) : ℂ := 1 + (z - z⁻¹) / 2

/-- The second ratio B in the separation argument. -/
def gateB (z : ℂ) : ℂ := 1 + (z - z⁻¹) * (1 - z⁻¹) / 4

private def coeff₂ (x : ℝ) := 36*x^4 + 192*x^3 + 300*x^2 + 168*x + 24

private def coeff₁ (x : ℝ) := 42*x^4 + 216*x^3 + 216*x^2 + 48*x

private def coeff₀ (x : ℝ) := 3*x^6 + 12*x^5 + 48*x^4 + 72*x^3 + 8*x^2 + 8*x

/-- The strict gap is a sum of a square and a positive polynomial. -/
private theorem quadratic_pos {x : ℝ} (hx : 0 < x) (u : ℝ) :
    0 < coeff₂ x * u^2 - coeff₁ x * u + coeff₀ x := by
  have hdisc : 0 < 4 * coeff₂ x * coeff₀ x - coeff₁ x ^ 2 := by
    rw [show 4 * coeff₂ x * coeff₀ x - coeff₁ x ^ 2 =
      12*x*(36*x^9 + 336*x^8 + 1497*x^7 + 3792*x^6 + 4800*x^5 +
        2480*x^4 + 112*x^3 + 96*x^2 + 320*x + 64) by
          unfold coeff₂ coeff₁ coeff₀
          ring]
    positivity
  have hp : 0 < 4 * coeff₂ x := by unfold coeff₂; positivity
  apply pos_of_mul_pos_right _ hp.le
  linarith only [sq_nonneg (2 * coeff₂ x * u - coeff₁ x), hdisc]

/-- Real coordinates of the two increments after scaling by q = 1 / ‖z‖. -/
private def energy (q c : ℝ) : ℝ :=
  let d := (1 + q^2)^2 - 4 * q^2 * c^2
  let e := 1 + q^2 - 2 * q * c
  let a := (1 - q^2) * c
  let b := a * (1 - q * c) - (1 + q^2) * q * (1 - c^2)
  (q^2 + q * a + d/4) + (q^2 + q * b/2 + d * e/16)

private theorem energy_gap {q c : ℝ} (hq : 1 < q) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    q^2 + 1 - (q^2 - q)/6 < energy q c := by
  let x := q - 1
  let u := 1 - c
  have hx : 0 < x := sub_pos.mpr hq
  have hu : 0 ≤ u := sub_nonneg.mpr hc'
  have hu' : 0 ≤ 1-u := by dsimp [u]; linarith
  have eq : 48 * (energy q c - (q^2 + 1 - (q^2 - q)/6)) =
      (coeff₂ x * u^2 - coeff₁ x * u + coeff₀ x) +
         24 * (1+x)^3 * u^2 * (1-u) + 6 * x^5 * u := by
    unfold energy coeff₂ coeff₁ coeff₀
    dsimp [x, u]
    ring
  have hpos : 0 < 48 * (energy q c - (q^2 + 1 - (q^2 - q)/6)) := by
    rw [eq]
    have := quadratic_pos hx u
    positivity
  linarith

private theorem translated_sq (q : ℝ) (v : ℂ) :
    ‖(q : ℂ) + v‖^2 = q^2 + 2 * q * v.re + Complex.normSq v := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal,
    Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem scaled_energy (q : ℝ) (w : ℂ) (hw : ‖w‖ = 1) :
    let d := w - (q : ℂ)^2 * conj w
    let e := 1 - (q : ℂ) * conj w
    ‖(q : ℂ) + d/2‖^2 + ‖(q : ℂ) + d*e/4‖^2 = energy q w.re := by
  intro d e
  have hw' : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have dRe : d.re = (1 - q^2) * w.re := by
    simp [d, pow_two, Complex.mul_re]
    ring
  have dIm : d.im = (1 + q^2) * w.im := by
    simp [d, pow_two, Complex.mul_im]
    ring
  have eRe : e.re = 1 - q * w.re := by simp [e, Complex.mul_re]
  have eIm : e.im = q * w.im := by simp [e, Complex.mul_im]
  have dSq : Complex.normSq d = (1 + q^2)^2 - 4 * q^2 * w.re^2 := by
    rw [Complex.normSq_apply, dRe, dIm]
    linear_combination (1 + q^2)^2 * hw'
  have eSq : Complex.normSq e = 1 + q^2 - 2 * q * w.re := by
    rw [Complex.normSq_apply, eRe, eIm]
    linear_combination q^2 * hw'
  have deRe : (d * e).re = (1 - q^2) * w.re * (1 - q*w.re) -
      (1 + q^2) * q * (1 - w.re^2) := by
    rw [Complex.mul_re, dRe, eRe, dIm, eIm]
    linear_combination -(1 + q^2) * q * hw'
  rw [translated_sq, translated_sq, Complex.normSq_div, Complex.normSq_div,
    Complex.normSq_mul, dSq, eSq]
  have h2 : (d / 2).re = d.re / 2 := by simp
  have h4 : (d * e / 4).re = (d * e).re / 4 := by
    rw [Complex.div_re]
    norm_num [Complex.normSq_apply]
    ring
  rw [h2, h4, dRe, deRe]
  norm_num [energy, Complex.normSq_ofNat]
  ring

/-- Strict lower bound on the sum of squared gate ratios. The hypothesis on A
is automatic in an alleged coincidence with a positive exponent. -/
theorem gate_energy_gt {z : ℂ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1)
    (hA : ‖gateA z‖ ≤ 1) :
    1 + ‖z‖^2 - (1 - ‖z‖)/6 < ‖gateA z‖^2 + ‖gateB z‖^2 := by
  let q := ‖z‖⁻¹
  let w := (q : ℂ) * z
  have hq : 1 < q := one_lt_inv₀ h0 |>.mpr h1
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hqt : q * ‖z‖ = 1 := inv_mul_cancel₀ h0.ne'
  have hw : ‖w‖ = 1 := by
    rw [show w = (q : ℂ) * z by rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq0, hqt]
  have hi : z⁻¹ = (q : ℂ) * conj w := by
    apply mul_left_cancel₀ (norm_pos_iff.mp h0)
    rw [mul_inv_cancel₀ (norm_pos_iff.mp h0)]
    calc
      (1 : ℂ) = w * conj w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
      _ = z * ((q : ℂ) * conj w) := by unfold w; ring
  have sa : (q : ℂ) * gateA z = (q : ℂ) + (w - (q : ℂ)^2 * conj w)/2 := by
    rw [gateA, hi]
    unfold w
    ring
  have sb : (q : ℂ) * gateB z =
      (q : ℂ) + (w - (q : ℂ)^2 * conj w) * (1 - (q : ℂ)*conj w)/4 := by
    rw [gateB, hi]
    unfold w
    ring
  have hc : 0 ≤ w.re := by
    have hreal : ((q : ℂ) * gateA z).re ≤ q := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      exact mul_le_of_le_one_right hq0.le hA
    rw [sa] at hreal
    simp [pow_two, Complex.mul_re] at hreal
    by_contra! hneg
    have hsq : 1 < q * q := by nlinarith
    linarith only [hreal, mul_neg_of_pos_of_neg (sub_pos.mpr hsq) hneg]
  have hc' : w.re ≤ 1 := (Complex.re_le_norm w).trans hw.le
  have he : q^2 * (‖gateA z‖^2 + ‖gateB z‖^2) = energy q w.re := by
    have hh := scaled_energy q w hw
    dsimp only at hh
    rw [← sa, ← sb, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq0] at hh
    rw [mul_add, ← mul_pow, ← mul_pow]
    exact hh
  apply lt_of_mul_lt_mul_left _ (sq_nonneg q)
  rw [he]
  have hleft : q^2 * (1 + ‖z‖^2 - (1 - ‖z‖)/6) =
      q^2 + 1 - (q^2 - q)/6 := by
    linear_combination (q * ‖z‖ + 1 + q/6) * hqt
  rw [hleft]
  exact energy_gap hq hc hc'

private theorem sixthRoot_tangent {t : ℝ} (ht : 0 < t) :
    t ^ (1/6 : ℝ) ≤ 1 - (1-t)/6 := by
  let u := t ^ (1/6 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu6 : u^6 = t := by
    unfold u
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hs : 0 ≤ (u-1)^2 * (u^4 + 2*u^3 + 3*u^2 + 4*u + 5) := by positivity
  change u ≤ _
  linarith only [hs, hu6]

/-- The power envelope uses only the sum constraint and the two individual
upper bounds. It includes equality in all three exponent hypotheses. -/
theorem power_envelope {a b t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hab : 13/12 ≤ a+b) :
    (t^a)^2 + (t^b)^2 ≤ 1 + t^2 - (1-t)/6 := by
  have hbase : t ^ (2 : ℝ) = t^2 := by norm_cast
  have hA : t^2 ≤ (t^a)^2 := by
    rw [← Real.rpow_mul_natCast ht.le, ← hbase]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht'
    norm_num
    linarith
  have hB : t^2 ≤ (t^b)^2 := by
    rw [← Real.rpow_mul_natCast ht.le, ← hbase]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht'
    norm_num
    linarith
  have hprod : (t^a)^2 * (t^b)^2 ≤ t^2 * (1 - (1-t)/6) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sixthRoot_tangent ht) (sq_nonneg t))
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le,
      ← Real.rpow_add ht, ← hbase, ← Real.rpow_add ht]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht'
    norm_num
    linarith
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  linarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB), hprod]

/-- Lemma 10.2. The two complex modulus equations cannot hold simultaneously
inside the unit disk. -/
theorem no_inside_gate {z : ℂ} {a b : ℝ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1)
    (ha : 3/4 < a) (ha' : a < 1) (hb : 1/3 < b) (hb' : b < 1)
    (hA : ‖gateA z‖ = ‖z‖ ^ a) (hB : ‖gateB z‖ = ‖z‖ ^ b) : False := by
  have hsmall : ‖gateA z‖ ≤ 1 := by
    rw [hA]
    exact Real.rpow_le_one h0.le h1.le (by linarith)
  have h := gate_energy_gt h0 h1 hsmall
  rw [hA, hB] at h
  exact (power_envelope h0 h1.le ha'.le hb'.le (by linarith)).not_gt h

open Polynomial

/-- The two sparse polynomials in Section 10, before the shorter column
replacement. They are defined over the coefficient ring used in each step. -/
def gateU (R : Type*) [CommRing R] (h i : ℕ) : R[X] :=
  X ^ (2*h) + 2 * X^h - 1 - 2 * X^(h+i)

def gateV (R : Type*) [CommRing R] (h j : ℕ) : R[X] :=
  X ^ (3*h) + 3 * X^(2*h) - X^h + 1 - 4 * X^(2*h+j)

private theorem gate_equations {z a b : ℂ}
    (hu : z^2 + 2*z - 1 - 2*z*a = 0)
    (hv : z^3 + 3*z^2 - z + 1 - 4*z^2*b = 0) :
    z ≠ 0 ∧ gateA z = a ∧ gateB z = b := by
  have hz : z ≠ 0 := by
    intro hz
    rw [hz] at hu
    norm_num at hu
  refine ⟨hz, ?_, ?_⟩
  · unfold gateA
    field_simp
    linear_combination hu
  · unfold gateB
    field_simp
    linear_combination hv

private theorem gate_values {h i j : ℕ} {y : ℂ}
    (hu : (gateU ℂ h i).IsRoot y) (hv : (gateV ℂ h j).IsRoot y) :
    y^h ≠ 0 ∧ gateA (y^h) = y^i ∧ gateB (y^h) = y^j := by
  have hy2 : y^(2*h) = (y^h)^2 := by rw [mul_comm 2 h, pow_mul]
  have hy3 : y^(3*h) = (y^h)^3 := by rw [mul_comm 3 h, pow_mul]
  apply gate_equations
  · rw [IsRoot.def] at hu
    simp [gateU, pow_add, hy2] at hu
    linear_combination hu
  · rw [IsRoot.def] at hv
    simp [gateV, pow_add, hy2, hy3] at hv
    linear_combination hv

private theorem ratio_norm (y : ℂ) {h : ℕ} (hh : 0 < h) (n : ℕ) :
    ‖y^n‖ = ‖y^h‖ ^ ((n : ℝ) / h) := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  rw [norm_pow, norm_pow, ← Real.rpow_natCast_mul (norm_nonneg y) h,
    mul_div_cancel₀ _ hp.ne', Real.rpow_natCast]

/-- Every common complex root of the actual U and V is outside the open unit disk. -/
theorem common_root_norm_ge {h i j : ℕ} (lai : 3*h < 4*i) (hi : i < h)
    (lbj : h < 3*j) (hj : j < h) {y : ℂ}
    (hu : (gateU ℂ h i).IsRoot y) (hv : (gateV ℂ h j).IsRoot y) :
    1 ≤ ‖y‖ := by
  have hh : 0 < h := by omega
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  have hia : (3 : ℝ)*h < 4*i := by exact_mod_cast lai
  have hib : (h : ℝ) < 3*j := by exact_mod_cast lbj
  obtain ⟨hz,ha,hb⟩ := gate_values hu hv
  by_contra! hy
  have hlt : ‖y^h‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hy hh.ne'
  apply no_inside_gate (a := (i : ℝ)/h) (b := (j : ℝ)/h) (norm_pos_iff.mpr hz) hlt
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_one hp]
    exact_mod_cast hi
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_one hp]
    exact_mod_cast hj
  · rw [ha]
    exact ratio_norm y hh i
  · rw [hb]
    exact ratio_norm y hh j

private theorem unit_gate {z : ℂ} (hz : ‖z‖ = 1) (ha : ‖gateA z‖ = 1) : z = z⁻¹ := by
  have hre : (gateA z).re = 1 := by
    simp [gateA, Complex.inv_eq_conj hz]
  have him : (gateA z).im = 0 := by
    have hsq : (gateA z).re * (gateA z).re + (gateA z).im * (gateA z).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
    rw [hre] at hsq
    nlinarith
  have hg : gateA z = 1 := Complex.ext hre him
  unfold gateA at hg
  linear_combination 2 * hg

private theorem eval_euler (y : ℂ) (n : ℕ) :
    y * eval y (derivative (X^n)) = n * y^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow, eval_mul, eval_C, eval_X_pow, Nat.add_sub_cancel, pow_succ y n]
    ring

private theorem unit_simple {h i j : ℕ} (hi : i < h) {y : ℂ}
    (hu : (gateU ℂ h i).IsRoot y) (hv : (gateV ℂ h j).IsRoot y) (hy : ‖y‖ = 1) :
    y^(2*h) = 1 ∧ ¬(derivative (gateU ℂ h i)).IsRoot y := by
  obtain ⟨hz,ha,_⟩ := gate_values hu hv
  have hn : ‖y^h‖ = 1 := by rw [norm_pow, hy, one_pow]
  have hi' : y^h = (y^h)⁻¹ :=
    unit_gate hn (by rw [ha, norm_pow, hy, one_pow])
  have heq : y^(2*h) = 1 := by
    rw [two_mul, pow_add]
    exact (congrArg (fun w => y^h * w) hi').trans (mul_inv_cancel₀ hz)
  have ha' : y^i = 1 := by rw [← ha, gateA, ← hi']; simp
  refine ⟨heq, ?_⟩
  intro hd
  rw [IsRoot.def] at hd
  have hs : y * eval y (derivative (gateU ℂ h i)) =
      (2 : ℂ) * h - 2 * i * y^h := by
    have hhi : y^(h+i) = y^h := by rw [pow_add, ha', mul_one]
    have h₂ := eval_euler y (2*h)
    have h₁ := eval_euler y (h+i)
    rw [heq] at h₂
    rw [hhi] at h₁
    push_cast at h₁ h₂
    simp only [gateU, map_sub, map_add, derivative_one, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, sub_zero, eval_sub, eval_add,
      eval_mul, eval_ofNat]
    linear_combination h₂ + 2 * eval_euler y h - 2 * h₁
  rw [hd, mul_zero] at hs
  have hcast : (h : ℂ) = (i : ℂ) * y^h := by linear_combination -hs / 2
  have hnorm := congrArg norm hcast
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, hn, mul_one] at hnorm
  exact (Nat.ne_of_lt hi) (by exact_mod_cast hnorm.symm)

private theorem prod_norm_ge (s : Multiset ℂ) (hs : ∀ y ∈ s, 1 ≤ ‖y‖) :
    1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (hs y (by simp))
      (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))

private theorem unit_of_member {s : Multiset ℂ} (hs : ∀ y ∈ s, 1 ≤ ‖y‖)
    (hp : ‖s.prod‖ = 1) {y : ℂ} (hy : y ∈ s) : ‖y‖ = 1 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [Multiset.prod_cons, norm_mul] at hp
  have ht := prod_norm_ge t (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
  exact le_antisymm ((le_mul_of_one_le_right (norm_nonneg _) ht).trans hp.le)
    (hs _ (by simp))

/-- A monic common divisor with a unit-modulus constant term has no repeated
roots and is supported on the 2h-th roots of unity. -/
theorem complex_factor_dvd {h i j : ℕ} (lai : 3*h < 4*i) (hi : i < h)
    (lbj : h < 3*j) (hj : j < h) {p : ℂ[X]} (hp : p.Monic)
    (hp0 : ‖p.coeff 0‖ = 1) (hu : p ∣ gateU ℂ h i) (hv : p ∣ gateV ℂ h j) :
    p ∣ X^(2*h) - 1 := by
  classical
  have hh : h ≠ 0 := by omega
  have h2 : 2*h ≠ 0 := by omega
  have hplus : h+i ≠ 0 := by omega
  have hu0 : gateU ℂ h i ≠ 0 := by
    intro he
    have := congrArg (eval (0 : ℂ)) he
    simp [gateU, zero_pow hh, zero_pow h2, zero_pow hplus] at this
  have ht0 : (X : ℂ[X]) ^ (2*h) - 1 ≠ 0 := by
    intro he
    have := congrArg (eval (0 : ℂ)) he
    simp [zero_pow h2] at this
  have hs := IsAlgClosed.splits p
  have hprod : ‖p.roots.prod‖ = 1 := by
    rw [hs.coeff_zero_eq_prod_roots_of_monic hp, norm_mul, norm_pow] at hp0
    simpa using hp0
  have hge : ∀ y ∈ p.roots, 1 ≤ ‖y‖ := by
    intro y hy
    have yr := (mem_roots hp.ne_zero).mp hy
    exact common_root_norm_ge lai hi lbj hj (yr.dvd hu) (yr.dvd hv)
  apply hs.dvd_of_roots_le_roots hp.ne_zero
  rw [Multiset.le_iff_count]
  intro y
  by_cases hy : y ∈ p.roots
  · have yr := (mem_roots hp.ne_zero).mp hy
    obtain ⟨ht, hd⟩ := unit_simple hi (yr.dvd hu) (yr.dvd hv) (unit_of_member hge hprod hy)
    have hn : 0 < Multiset.count y ((X : ℂ[X]) ^ (2*h) - 1).roots := by
      rw [Multiset.count_pos, mem_roots ht0, IsRoot.def, eval_sub, eval_X_pow,
        eval_one, ht, sub_self]
    refine (Multiset.le_iff_count.mp (roots.le_of_dvd hu0 hu) y).trans ?_
    apply le_trans _ hn
    rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot hu0]
    exact fun he => hd he.2
  · rw [Multiset.count_eq_zero.mpr hy]
    exact Nat.zero_le _

private theorem integral_monic {h i : ℕ} (hi : i < h) : (gateU ℤ h i).Monic := by
  unfold gateU
  rw [add_sub_assoc, add_sub_assoc]
  apply monic_X_pow_add
  have deg (n : ℕ) : natDegree ((2 : ℤ[X]) * X^n) ≤ n := by
    apply natDegree_mul_le.trans
    simp
  have ht : natDegree ((2 : ℤ[X])*X^h - 1 - 2*X^(h+i)) < 2*h := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (natDegree_sub_le _ _)
      apply max_lt
      · exact lt_of_le_of_lt (deg h) (by omega)
      · rw [natDegree_one]
        omega
    · exact lt_of_le_of_lt (deg (h+i)) (by omega)
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ht)

private theorem factor_constant {h i : ℕ} (hi : i < h) {p : ℚ[X]} (hp : p.Monic)
    (hu : p ∣ gateU ℚ h i) : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
  let f := algebraMap ℤ ℚ
  have hu' : p ∣ (gateU ℤ h i).map f := by simpa [gateU] using hu
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ (integral_monic hi) hu'
  rw [hp.leadingCoeff, map_one, mul_one] at hg
  have hgm : g.Monic :=
    monic_of_injective (IsFractionRing.injective ℤ ℚ) (by rw [hg]; exact hp)
  have hdiv : g ∣ gateU ℤ h i := by
    apply (modByMonic_eq_zero_iff_dvd hgm).mp
    apply Polynomial.map_injective f (IsFractionRing.injective ℤ ℚ)
    rw [Polynomial.map_zero, map_modByMonic f hgm]
    apply (modByMonic_eq_zero_iff_dvd (hgm.map f)).mpr
    exact hg.symm ▸ hu'
  have hh : h ≠ 0 := by omega
  have h2 : 2*h ≠ 0 := by omega
  have hplus : h+i ≠ 0 := by omega
  have hneg : eval (0 : ℤ) g ∣ -1 := by
    have := eval_dvd (x := (0 : ℤ)) hdiv
    simpa [gateU, zero_pow hh, zero_pow h2, zero_pow hplus] using this
  have hunit := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr (dvd_neg.mp hneg))
  rw [← hg, coeff_map, coeff_zero_eq_eval_zero]
  rcases hunit with hu | hu <;> simp [hu]

/-- Exact common-factor statement in the proof of Theorem 10.1, over ℚ.
Integrality of the monic factor is derived from U and the exponent bounds. -/
theorem monic_factor_dvd {h i j : ℕ} (lai : 3*h < 4*i) (hi : i < h)
    (lbj : h < 3*j) (hj : j < h) {p : ℚ[X]} (hp : p.Monic)
    (hu : p ∣ gateU ℚ h i) (hv : p ∣ gateV ℚ h j) :
    p ∣ X^(2*h) - 1 := by
  let f := Rat.castHom ℂ
  apply (Polynomial.map_dvd_map' f).mp
  have hc : ‖(p.map f).coeff 0‖ = 1 := by
    rw [coeff_map]
    rcases factor_constant hi hp hu with he | he <;> simp [he]
  have hu' : p.map f ∣ gateU ℂ h i := by
    simpa [gateU] using Polynomial.map_dvd f hu
  have hv' : p.map f ∣ gateV ℂ h j := by
    simpa [gateV] using Polynomial.map_dvd f hv
  simpa using complex_factor_dvd lai hi lbj hj (hp.map f) hc hu' hv'

/-- In particular the rational gcd divides X^(2h)-1, including multiplicities. -/
theorem gate_gcd_dvd {h i j : ℕ} (lai : 3*h < 4*i) (hi : i < h)
    (lbj : h < 3*j) (hj : j < h) :
    gcd (gateU ℚ h i) (gateV ℚ h j) ∣ X^(2*h) - 1 := by
  have hu : gateU ℚ h i ≠ 0 := by
    have hh := (integral_monic hi).map (algebraMap ℤ ℚ)
    simpa [gateU] using hh.ne_zero
  have hne := ne_zero_of_dvd_ne_zero hu (gcd_dvd_left (gateU ℚ h i) (gateV ℚ h j))
  apply normalize_dvd_iff.mp
  exact monic_factor_dvd lai hi lbj hj (monic_normalize hne)
    (normalize_dvd_iff.mpr (gcd_dvd_left _ _)) (normalize_dvd_iff.mpr (gcd_dvd_right _ _))

end RareGates
