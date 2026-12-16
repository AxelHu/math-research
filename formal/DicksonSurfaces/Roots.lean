import DicksonSurfaces.Bounds
import Mathlib.Tactic.Ring

/-! The Dickson polynomial of degree five, its real fibers above 2,
and two algebraic calculations on the torus. -/

noncomputable section
namespace DicksonSurfaces

def quintic {K : Type*} [CommRing K] (x : K) := x^5 - 5*x^3 + 5*x

theorem dickson {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    quintic (x+x⁻¹) = x^5+(x⁻¹)^5 := by
  unfold quintic
  field_simp
  ring

theorem factor {K : Type*} [CommRing K] (x : K) :
    quintic x - 2 = (x-2)*(x^2+x-1)^2 := by unfold quintic; ring

theorem strict : StrictMonoOn (quintic (K := ℝ)) (Set.Ici 2) := by
  intro x hx y _ h
  change 2 ≤ x at hx
  have a : 0 < x^2+x-1 := by nlinarith [sq_nonneg x]
  have b : x^2+x-1 < y^2+y-1 := by nlinarith
  have c := mul_lt_mul_of_pos_right (sub_lt_sub_right h 2) (pow_pos a 2)
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le b.le 2)
    (sub_nonneg.mpr (hx.trans h.le))
  linarith only [factor x, factor y, c, d]

theorem real_fiber {x y : ℝ} (h : 2 < quintic x)
    (eq : quintic x = quintic y) : x = y := by
  have aux {t : ℝ} (ht : 2 < quintic t) : 2 ≤ t := by
    by_contra! hn
    have neg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (sq_nonneg (t^2+t-1))
    linarith [factor t]
  exact strict.injOn (aux h) (aux (by rwa [← eq])) eq

/-- Nonzero elements summing to zero with reciprocals summing to zero
occur in opposite pairs. -/
theorem paired {K : Type*} [Field K] {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (sum : a+b+c+d = 0) (inv : a⁻¹+b⁻¹+c⁻¹+d⁻¹ = 0) :
    a+b = 0 ∨ a+c = 0 ∨ a+d = 0 := by
  field_simp at inv
  have f : (a+b)*(a+c)*(a+d) = 0 := by linear_combination a^2*sum + inv
  simpa only [mul_eq_zero, or_assoc] using f

theorem two_roots {K : Type*} [Field K] (r e : K) :
    (e-e⁻¹)*r = (e*r+e⁻¹*r⁻¹) - e⁻¹*(r+r⁻¹) ∧
    (e-e⁻¹)*r⁻¹ = e*(r+r⁻¹) - (e*r+e⁻¹*r⁻¹) := by
  constructor <;> ring

end DicksonSurfaces
