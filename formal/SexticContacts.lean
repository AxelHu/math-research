import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Algebraic core of the sextic paper. In particular `rowB` proves the
rational-points calculation on the quadric B in integer homogeneous
coordinates, by a direct descent (without trigonometry).
Classification of divisor classes, enumeration and geometry are not
encoded here.
-/

namespace SexticContacts

theorem adjunction (d genus q : ℤ) (h : q+2*d = 2*genus-2) :
    -(36*q-12*d*d+6*d*d) = 6*d^2 + 72*(d+1-genus) := by
  linarith

theorem wronskian (n d g : ℤ) (hn : 8 ≤ n) (hd : 1 ≤ d) (hg : g ≤ 1)
    (h : 4*(n-2)*d ≤ 3*n*d + 6*(g-1)) : g=1 ∧ n=8 := by
  have h0 : 0 ≤ (n-8)*d := mul_nonneg (by omega) (by omega)
  have h1 : (n-8)*d = 0 := by nlinarith
  rcases mul_eq_zero.mp h1 with h2|h2
  · constructor <;> nlinarith
  · omega

def K (x y : ℤ) := x^2 - x*y + y^2

theorem ellipse (x y : ℤ) : (x+y)^2+3*(x-y)^2=4*K x y := by
  unfold K
  ring

theorem diagC (x y : ℤ) : x^6-y^6 =
    ((x^3+2*x*y^2)-(y^3+2*y*x^2))*((x^3+2*x*y^2)+(y^3+2*y*x^2)) := by ring

theorem diagD (x y : ℤ) : x^6+y^6 =
    (x^3-2*x*y^2)^2+(y^3-2*y*x^2)^2 := by ring

theorem cubicDirections (e t s : ℤ) (he : e^2=1) :
    (t^3+2*e*t)*(1+2*e*s^2)-(s^3+2*e*s)*(1+2*e*t^2) =
    (t-s)*(t^2-3*t*s+s^2+2*e+2*e*t^2*s^2) := by
  linear_combination 4*t*s*(s-t)*he

theorem discC (t w : ℝ) :
    (w^2 = -8*t^4-11*t^2-8) → False := by
  intro h
  nlinarith [sq_nonneg (t^2)]

private theorem sq3 (x : ℤ) : x^2%3 = 0 ∨ x^2%3 = 1 := by
  rw [pow_two, Int.mul_emod]
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases hx with h|h|h <;> rw [h] <;> decide

private theorem sq3zero (x : ℤ) (hx : x^2%3=0) : 3 ∣ x := by
  rw [pow_two, Int.mul_emod] at hx
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h
  · exact Int.dvd_of_emod_eq_zero h
  · rw [h] at hx; contradiction
  · rw [h] at hx; contradiction

private theorem sq3unit (x : ℤ) (h : ¬3 ∣ x) : x^2%3=1 :=
  (sq3 x).resolve_left fun a => h (sq3zero x a)

theorem discD (a b w : ℤ) (hn : ¬(3 ∣ a ∧ 3 ∣ b))
    (h : w^2=8*a^4-11*a^2*b^2+8*b^4) : False := by
  have h0 : a^2%3≠0 ∨ b^2%3≠0 := by
    by_contra! he
    exact hn ⟨sq3zero _ he.1,sq3zero _ he.2⟩
  have h1 : w^2%3=2 := by
    rw [h,show a^4=(a^2)^2 by ring,show b^4=(b^2)^2 by ring,
        sq (a^2),sq (b^2), Int.add_emod, Int.sub_emod,
        Int.mul_emod 8,Int.mul_emod (a^2),Int.mul_emod (11*a^2),Int.mul_emod 11,
        Int.mul_emod 8 (b^2*b^2),Int.mul_emod (b^2)]
    rcases sq3 a with ha|ha <;> rcases sq3 b with hb|hb <;> first | omega | rw [ha,hb];decide
  have := sq3 w
  omega

private theorem normDiv (L U R : ℤ) (h : U^2+3*R^2=L^2)
    (hd : 3 ∣ L) : 3∣U ∧ 3∣R := by
  obtain ⟨l,rfl⟩ := hd
  have hu : (3:ℤ) ∣ U^2 := ⟨3*l^2-R^2, by linarith⟩
  have u := sq3zero U (Int.emod_eq_zero_of_dvd hu)
  obtain ⟨a,rfl⟩ := u
  refine ⟨dvd_mul_right _ _, sq3zero _ (Int.emod_eq_zero_of_dvd ?_)⟩
  exact ⟨l^2-a^2, by linarith⟩

private theorem nonsquare (L R A : ℤ) (hl : ¬3∣L)
    (h : A^2=3*L^2*(-L^4-13*R^2*L^2+64*R^4)) : False := by
  have ha : (3:ℤ)∣A^2 := ⟨L^2*(-L^4-13*R^2*L^2+64*R^4), by linarith⟩
  obtain ⟨a,rfl⟩ := sq3zero _ (Int.emod_eq_zero_of_dvd ha)
  have hh : (3:ℤ) ∣ L^2*(-L^4-13*R^2*L^2+64*R^4) := ⟨a^2, by linarith⟩
  have h0 := Int.emod_eq_zero_of_dvd hh
  rw [show L^4=(L^2)*(L^2) by ring,show R^4=(R^2)*(R^2) by ring,
      Int.mul_emod, Int.add_emod, Int.sub_emod, Int.neg_emod, Int.mul_emod (L^2) (L^2),
      Int.mul_emod (13*R^2), Int.mul_emod 13,Int.mul_emod 64, Int.mul_emod (R^2) (R^2),
      sq3unit L hl] at h0
  have hnot : ¬(3:ℤ)∣L^2*L^2 := by
    intro he
    have e := Int.emod_eq_zero_of_dvd he
    rw [Int.mul_emod, sq3unit L hl] at e
    contradiction
  rw [if_neg hnot] at h0
  rcases sq3 R with h'|h' <;> rw [h'] at h0 <;> norm_num at h0

private theorem three_adic (L U R V S : ℤ) (hl : 0<L)
    (hu : U^2+3*R^2=L^2) (hv : V^2+3*S^2=L^2)
    (h : 5*U*L^2=4*(L^2-2*U^2)*V) : False := by
  by_cases hd : 3∣L
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := normDiv _ _ _ hu hd
    obtain ⟨⟨c,rfl⟩,⟨d,rfl⟩⟩ := normDiv _ _ _ hv hd
    obtain ⟨l,rfl⟩ := hd
    exact three_adic l a b c d (by omega) (by linarith) (by linarith) (by linarith)
  apply nonsquare L R (4*(L^2-2*U^2)*S) hd
  have h1 : 16*(L^2-2*U^2)^2*V^2=25*U^2*L^4 := by
    linear_combination -(5*U*L^2+4*(L^2-2*U^2)*V)*h
  have h2 : 16*(L^2-2*U^2)^2*(3*S^2)=16*(L^2-2*U^2)^2*L^2-25*U^2*L^4 := by
    linear_combination 16*(L^2-2*U^2)^2*hv-h1
  rw [show U^2=L^2-3*R^2 by linarith] at h2 ⊢
  linarith
termination_by L.toNat
decreasing_by omega

private theorem trig (a b c d L M : ℤ)
    (ha : a^2+3*b^2=L) (hc : c^2+3*d^2=M) :
    (b*c-a*d)*(5*(a*c-3*b*d)*L*M +
        4*(2*(a*c-3*b*d)^2-L*M)*(a*c+3*b*d)) =
        3*(a*b*(3*a^2+b^2)*M^2-c*d*(3*c^2+d^2)*L^2) := by
  subst L M
  ring

private theorem det_zero (a b c d L : ℤ)
    (hl : 0<L) (ha : a^2+3*b^2=L) (hc : c^2+3*d^2=L)
    (h : a*b*(3*a^2+b^2)=c*d*(3*c^2+d^2)) : b*c-a*d=0 := by
  have hh := trig _ _ _ _ _ _ ha hc
  rw [h,sub_self,mul_zero] at hh
  rcases mul_eq_zero.mp hh with h0|h0
  · exact h0
  exfalso
  apply three_adic L (a*c-3*b*d) (a*d+b*c) (a*c+3*b*d) (b*c-a*d) hl
  · calc _ = (a^2+3*b^2)*(c^2+3*d^2) := by ring
         _ = _ := by rw [ha,hc,pow_two]
  · calc _ = (a^2+3*b^2)*(c^2+3*d^2) := by ring
         _ = _ := by rw [ha,hc,pow_two]
  · linarith

/-- Any rational point of orbit B with integer homogeneous coordinates
has the two ordered pairs equal up to simultaneous sign. -/
theorem rowB (x y u v : ℤ) (h0 : 0 < K x v) (hk : K x v = K u y)
    (hs : x^6+y^6=u^6+v^6) :
    (x=u ∧ v=y) ∨ (x= -u ∧ v= -y) := by
  have hdet : x*y-u*v=0 := by
    have haux : (x+v)*(x-v)*(3*(x+v)^2+(x-v)^2) =
                 (u+y)*(u-y)*(3*(u+y)^2+(u-y)^2) := by
      apply mul_left_cancel₀ (show K x v ≠ 0 by omega)
      unfold K at hk ⊢
      linear_combination 4*hs - (u+y)*(u-y)*(3*(u+y)^2+(u-y)^2)*hk
    have h' := det_zero _ _ _ _ (4*K x v) (by omega) (ellipse x v)
      (by rw [hk]; exact ellipse u y) haux
    linarith
  have hdiv : (2*x*u-x*y-u*v+2*v*y)^2 = (2*K x v)^2 := by
    have hh : (2*x*u-x*y-u*v+2*v*y)^2+3*(x*y-u*v)^2=4*K x v*K u y := by
      unfold K
      ring
    rw [hdet, ←hk] at hh
    linarith
  have he : (2*x*u-x*y-u*v+2*v*y-2*K x v)*(2*x*u-x*y-u*v+2*v*y+2*K x v)=0 := by
    linarith
  unfold K at he hk
  rcases mul_eq_zero.mp he with e|e
  · left
    have hz : (x-u)^2+(v-y)^2+((x-u)-(v-y))^2=0 := by linarith
    constructor <;> nlinarith [sq_nonneg ((x-u)-(v-y)), sq_nonneg (x-u), sq_nonneg (v-y)]
  · right
    have hz : (x+u)^2+(v+y)^2+((x+u)-(v+y))^2=0 := by linarith
    constructor <;> nlinarith [sq_nonneg ((x+u)-(v+y)), sq_nonneg (x+u), sq_nonneg (v+y)]

end SexticContacts
