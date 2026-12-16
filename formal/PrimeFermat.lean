import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Arithmetic core of the degree bands and low-genus obstruction for Fermat surfaces.
The line-generator theorem, passage from curves to contact data, and
fixed-branch analysis are paper arguments. The larger finite rank proof
uses the separately supplied C++ checker; it is not an input to Lean.
-/

namespace PrimeFermat


section Prime

/-- An ordinary slope carrying at least p would force d ≥ p+3. -/
theorem spike_size (p d m : ℤ) (hp : 5 ≤ p) (h : p ≤ m)
    (h0 : p-1 ≤ d) (hpencil : 2*(d-1) ≤ p*(d-m)) :
    p+3 ≤ d := by
  have h1 : p+1 ≤ d := by
    by_contra! h'
    have ht : d-m ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ p) ht]
  have h2 : p+2 ≤ d := by
    by_contra! h'
    have ht : d-m ≤ 1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ p)]
  by_contra! h'
  have ht : d-m ≤ 2 := by omega
  nlinarith [mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ p)]

/-- A neighboring family with no spike must have constant ordinary
contacts. Its row sum contradicts the degree interval. -/
theorem no_spike (p d u s : ℤ) (hp : 5 ≤ p) (h : p+3 ≤ d)
    (hi : 2*d ≤ 3*(p-1)) (hs : 0 ≤ s) (hb : s ≤ 4)
    (row : d-1 = s+(p-3)*u) : False := by
  have hu : 2 ≤ u := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left (show u ≤ 1 by omega) (show 0 ≤ p-3 by omega)]
  have e2 : 2*p-5 ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ p-3 by omega)]
  omega

/-- The three-family sum and p prime to 3 pin the degree to p. -/
theorem prime_degree (p d u : ℤ) (hp : 5 ≤ p) (hmod : ¬ 3 ∣ p)
    (h0 : p-1 ≤ d) (hi : 2*d ≤ 3*(p-1))
    (rows : (p-3)*u = 3*(d-3)) : d=p := by
  have h1 : 2 ≤ u := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left (show u ≤ 1 by omega) (show 0 ≤ p-3 by omega)]
  have h2 : u ≤ 4 := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left (show 5 ≤ u by omega) (show 0 ≤ p-3 by omega)]
  interval_cases u <;> omega

/-- From p≥7 the two special slopes already sum to 2. -/
theorem ordinary_one (p u s : ℤ) (hp : 7 ≤ p) (hs : 0 ≤ s) (hb : s ≤ 4)
    (row : p-1 = s+(p-3)*u) : u=1 ∧ s=2 := by
  have hu : 1 ≤ u := by
    by_contra! e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ p-3 by omega) (show u ≤ 0 by omega)]
  have hv : u ≤ 1 := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ u by omega) (show 0 ≤ p-3 by omega)]
  have he : u = 1 := by omega
  subst u
  omega

theorem prime_square (p a b c sq : ℤ) (hp : 7 ≤ p)
    (ha : -1 ≤ a) (ha' : a ≤ 1) (hab : a+b=0) (hac : -a+c=0)
    (hs : -p*sq = (p-1)*(a^2+b^2+c^2)) : a=0 ∧ b=0 ∧ c=0 := by
  have he : b = -a := by omega
  have hf : c = a := by omega
  subst b; subst c
  have noOdd : -(p*sq) = (p-1)*3 → False := by
    intro h
    by_cases h' : sq ≤ -3
    · nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ p by omega)]
    · nlinarith [mul_le_mul_of_nonneg_left (show -2 ≤ sq by omega) (show 0 ≤ p by omega)]
  interval_cases a <;> norm_num at hs ⊢ <;> exact noOdd hs

end Prime

theorem pencil_bound (d t₁ t₂ t₃ : ℤ) (hd : d ≤ 7)
    (ha : 0 < t₁) (hb : 0 < t₂) (hc : 0 < t₃)
    (h1 : 4*t₁ ≤ d) (h2 : 4*t₂ ≤ d) (h3 : 4*t₃ ≤ d)
    (hp : (d-4*t₁)+(d-4*t₂)+(d-4*t₃) ≤ d) :
    4 ≤ d ∧ d ≤ 6 ∧ t₁ = 1 ∧ t₂ = 1 ∧ t₃ = 1 := by omega

theorem slope_congruence (u v : ℤ) (h : 5 ∣ 4*(u-v)) : 5 ∣ u-v := by omega

/-- The two partner families have total contact at least d−1 each.
The small interval remaining after this test makes the congruence exact. -/
theorem slope_eq (d u v : ℤ) (hd : d ≤ 6)
    (h0 : 0 ≤ u) (h1 : 0 ≤ v)
    (hu : 5*u + 2*(d-1) ≤ 5*d) (hv : 5*v + 2*(d-1) ≤ 5*d)
    (congr : 5 ∣ u-v) : u = v := by omega

/-- Row sums with paired slopes summing to 2, after centering at 1. -/
theorem degree (d a b c u v w : ℤ) (h4 : 4 ≤ d) (h6 : d ≤ 6)
    (h1 : 2+a+b+2*u=d-1) (h2 : 2-a+c+2*v=d-1)
    (h3 : 2-b-c+2*w=d-1) : d = 5 := by omega

theorem expand_square (a b c u v w : ℤ)
    (h1 : 2*u = -a-b) (h2 : 2*v = a-c) (h3 : 2*w = b+c) :
    4*(a^2+b^2+c^2+2*(u^2+v^2+w^2)) =
      4*(2*(a^2+b^2+c^2)+a*b-a*c+b*c) := by
  have e1 := congrArg (fun x : ℤ => x^2) h1
  have e2 := congrArg (fun x : ℤ => x^2) h2
  have e3 := congrArg (fun x : ℤ => x^2) h3
  dsimp at e1 e2 e3
  linarith

set_option maxHeartbeats 800000 in
/-- An integral self-intersection excludes the odd case. -/
theorem contact_rigidity (a b c u v w sq : ℤ)
    (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1)
    (h1 : 2*u = -a-b) (h2 : 2*v = a-c) (h3 : 2*w = b+c)
    (hs : -5*sq = 4*(a^2+b^2+c^2+2*(u^2+v^2+w^2))) :
    a=0 ∧ b=0 ∧ c=0 ∧ u=0 ∧ v=0 ∧ w=0 := by
  rw [expand_square a b c u v w h1 h2 h3] at hs
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at hs <;> omega

theorem conic_section (s p q : ℝ) :
    s*(s^4-5*s^2*p+5*p^2)-s*(s^4-5*s^2*q+5*q^2) =
    5*s*(p-q)*(p+q-s^2) := by ring

theorem pair (x y : ℝ) :
    x^5+y^5=(x+y)*((x+y)^4-5*(x+y)^2*(x*y)+5*(x*y)^2) := by ring

theorem square_completion (s D u : ℝ) (h : 5*D^2=1) :
    let p := u+(1+D)*s^2/2
    s^4-5*s^2*p+5*p^2 = 5*u*(u+D*s^2) := by
  dsimp
  linarith only [congrArg (fun z : ℝ => z*s^4) h]

theorem residual (s t D η u : ℝ) (h : 5*D^2=1) (hη : η^2=1) :
    let p := u+(1+D)*s^2/2
    let q := η*u+(1+η*D)*t^2/2
    s*(s^4-5*s^2*p+5*p^2)+t*(t^4-5*t^2*q+5*q^2) =
      5*(s+t)*u*(u+D*(s^2-s*t+t^2)) := by
  have h' : 5*(η*D)^2=1 := by rw [mul_pow, hη, one_mul, h]
  dsimp
  have h1 := square_completion s D u h
  have h2 := square_completion t (η*D) (η*u) h'
  dsimp at h1 h2
  rw [h1, h2]
  linarith only [congrArg (fun z : ℝ => z*(5*t*u*(u+D*t^2))) hη]

theorem fixed_line_bound (g defect fixed contact : ℕ)
    (hf : fixed ≤ 2*g+2) (hc : contact ≤ fixed+2*defect) :
    contact ≤ 2*(g+defect)+2 := by omega

theorem norm_budget (d g sq cost : ℤ)
    (adjunction : 2*g-2 = sq+d) (negative : 4*cost = 5*d^2-25*sq) :
    4*cost = 5*d^2+25*(d+2-2*g) := by linarith

section Bands

/-- The paired plane forces the band index below d/(p-1). -/
theorem band_index (p d e t z : ℤ) (hp : 5 ≤ p) (hz : 0 ≤ z)
    (total : d=(p-3)*e+t+z) (plane : 2*d ≤ (p-1)*t) :
    (p-1)*e ≤ d := by
  have h : 0 ≤ (p-3)*(d-(p-1)*e) := by
    linarith only [plane, mul_nonneg (show 0 ≤ p-1 by omega) hz,
      congrArg (fun x : ℤ => (p-1)*x) total]
  by_contra! hv
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (by omega) (by omega))

/-- Differences of two row indices cannot bridge the spacing p. -/
theorem row_equality (P d v w : ℤ) (hp : 0 < P) (hs : 10*d < P)
    (h₁ : P*v - P*w ≤ 10*d) (h₂ : P*w - P*v ≤ 10*d) :
    v=w := by
  rcases lt_trichotomy v w with lt|eq|lt
  · nlinarith [mul_le_mul_of_nonneg_left (show v+1 ≤ w by omega) (le_of_lt hp)]
  · exact eq
  · nlinarith [mul_le_mul_of_nonneg_left (show w+1 ≤ v by omega) (le_of_lt hp)]

/-- A short binomial section bounds the size of an exceptional contact. -/
theorem unit_spike (p d s h m z : ℝ) (hp : 1 < p) (hs : 0 < s)
    (hsq : s^2=p) (hd : 0 ≤ d) (hsize : d < (p-1)*s) (hh : h ≤ 2*s)
    (hcontact : p*z ≤ m) (hsec : (p-1)*m ≤ h*d) : z < 2 := by
  by_contra! hz
  have hp' : 0 < p-1 := by linarith
  have hm : 2*p ≤ m := by nlinarith
  linarith only [hsec, mul_le_mul_of_nonneg_left hm hp'.le,
    mul_le_mul_of_nonneg_right hh hd, mul_lt_mul_of_pos_left hsize hs,
    congrArg (fun x : ℝ => 2*(p-1)*x) hsq]

/-- The endpoint arithmetic at p−1 = 16e could only involve p = 65. -/
theorem endpoint (p e : ℤ) (h : (e+4)^2 < p) (hex : p ≠ 65) :
    16*e < p-1 := by
  have h' : (e+4)^2 ≤ p-1 := by omega
  by_contra! he
  have he4 : e=4 := by nlinarith [sq_nonneg (e-4)]
  subst e
  norm_num at h' he
  omega

/-- The power-map intersection bound forces the determinant cutoff f²<p. -/
theorem determinant_cutoff (p e f : ℤ) (he : 0 < e) (hex : p ≠ 65)
    (h : (e+4)^2 < p) (hi : f ≤ 4*e) (hf : 0 ≤ f)
    (hbezout : (p-1)*(f-e) ≤ 3*f^2) : f^2 < p := by
  have h16 := endpoint p e h hex
  have hs : (e+4)^2 ≤ p-1 := by omega
  by_contra! hsq
  have blo : e+4 ≤ f := by
    by_contra! hlt
    nlinarith [mul_nonneg (show 0 ≤ e+4-f by omega) (show 0 ≤ e+4+f by omega)]
  have convex := mul_nonneg (show 0 ≤ f-e-4 by omega) (show 0 ≤ 4*e-f by omega)
  by_cases one : 15*e+12 ≤ p-1
  · nlinarith only [hs, convex, hbezout, sq_nonneg (e+4), he,
      mul_nonneg (show 0 ≤ p-1-15*e-12 by omega) (show 0 ≤ f-e-4 by omega)]
  · nlinarith only [convex, hbezout, mul_pos he (show 0 < p-1-16*e by omega),
      mul_nonneg (show 0 ≤ 15*e+12-(p-1) by omega) (show 0 ≤ 4*e-f by omega)]

/-- All the short resonance vectors must be parallel. -/
theorem parallel (p a b c d r : ℤ) (hp : 0 < p)
    (h₁ : p ∣ a+r*b) (h₂ : p ∣ c+r*d)
    (hl : -p < a*d-c*b) (hr : a*d-c*b < p) : a*d=c*b := by
  obtain ⟨s,hs⟩ := h₁
  obtain ⟨t,ht⟩ := h₂
  have he : a*d-c*b = p*(s*d-t*b) := by
    linarith only [congrArg (fun z : ℤ => z*d) hs, congrArg (fun z : ℤ => z*b) ht]
  rcases lt_trichotomy (s*d-t*b) 0 with neg|zero|pos
  · nlinarith [mul_le_mul_of_nonneg_left (show s*d-t*b ≤ -1 by omega) hp.le]
  · rw [zero,mul_zero] at he
    omega
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ s*d-t*b by omega) hp.le]

/-- Two short independent rows with determinant p in the sharpness example. -/
theorem sharp_rows (p n t : ℤ) (h : t^2 ≤ n^2-p)
    (h' : n^2-p < (t+1)^2) (hn : 3*t < n) (hex : (n+t)*(n-t) ≠ p) :
    let c := n^2-p-t^2
    (n+t)*(n-t)-c=p ∧ 1 ≤ c ∧ c ≤ 2*t ∧ c < n-t ∧ c+(n-t) < (n+t)+1 := by
  dsimp
  have hc : n^2-p-t^2 ≠ 0 := by intro hc; apply hex; linarith
  have ht : n^2-p-t^2 ≤ 2*t := by nlinarith
  exact ⟨by ring,by omega,ht,by omega,by omega⟩

theorem equality_identity (a b c u v w : ℤ)
    (h₁ : 2*u = -a-b) (h₂ : 2*v = a-c) (h₃ : 2*w = b+c) :
    3*(a^2+b^2+c^2+2*(u^2+v^2+w^2)) =
    10*(u^2+v^2+w^2)+(a-b+c)^2 := by
  linarith only [congrArg (fun z : ℤ => z^2) h₁,
    congrArg (fun z : ℤ => z^2) h₂, congrArg (fun z : ℤ => z^2) h₃]

theorem equality_budget (D s w : ℤ) (hd : 5 ∣ D) (h : D ≤ 10) (hw : 0 ≤ w)
    (he : 3*D=20*w+s^2) : D=0 := by
  have h₁ : -5 ≤ s := by nlinarith
  have h₂ : s ≤ 5 := by nlinarith
  interval_cases s <;> norm_num at he <;> omega

end Bands

end PrimeFermat
