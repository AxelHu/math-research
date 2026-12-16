import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring

/-! Third coefficient extraction before reduction. D corresponds to functions
of t⁴ and E to functions of t², over the truncated valuation ring. -/

namespace VerticalQuintic

variable {R : Type*} [CommRing R] [CharP R 2]

structure Lane (R : Type*) [CommRing R] (t : R) where
  D : Subring R
  E : Subring R
  le : D ≤ E
  sq : ∀ z ∈ E, z^2 ∈ D
  t2 : t^2 ∈ E
  take : R →+ R
  even : ∀ z ∈ E, take z = 0
  first : ∀ z ∈ D, take (t*z) = 0
  third : ∀ z ∈ D, take (t^3*z) = z

def H (c d f g x : R) : R := c*x^3+d*x^2+f*x+g

variable {t : R} (L : Lane R t)

theorem sq_add (x y : R) : (x+y)^2=x^2+y^2 :=
  map_add (frobenius R 2) x y

theorem Lane.third_linear {x j r₀ r₂ η c f : R}
    (hx : x ∈ L.E) (hj : j ∈ L.E) (hr : r₀ ∈ L.D) (hs : r₂ ∈ L.D)
    (he : η ∈ L.D) (hc : c ∈ L.D) (hf : f ∈ L.D) :
    L.take (η*t*j^2*(c*(x+η*t*j)^2+f)*(r₀+t^2*r₂)) =
      η*j^2*((c*x^2+f)*r₂+η^2*c*j^2*r₀) := by
  have j2 := L.sq j hj
  have x2 := L.sq x hx
  have t4 : t^4 ∈ L.D := by simpa only [← pow_mul] using L.sq _ L.t2
  have p := L.D.add_mem (L.D.mul_mem hc x2) hf
  have q := L.D.mul_mem (L.D.mul_mem (L.D.pow_mem he 2) hc) j2
  calc
    _ = L.take (t * (η*j^2*((c*x^2+f)*r₀+t^4*(η^2*c*j^2)*r₂))
        + t^3 * (η*j^2*((c*x^2+f)*r₂+η^2*c*j^2*r₀))) := by
          rw [sq_add]; congr 1; ring
    _ = _ := by
      rw [map_add, L.first _ (L.D.mul_mem (L.D.mul_mem he j2)
        (L.D.add_mem (L.D.mul_mem p hr) (L.D.mul_mem (L.D.mul_mem t4 q) hs))),
        L.third _ (L.D.mul_mem (L.D.mul_mem he j2)
        (L.D.add_mem (L.D.mul_mem p hs) (L.D.mul_mem q hr))), zero_add]

theorem Lane.cubic {x j r₀ r₂ η c d f g : R}
    (hx : x ∈ L.E) (hj : j ∈ L.E) (hr : r₀ ∈ L.D) (hs : r₂ ∈ L.D)
    (he : η ∈ L.D) (hc : c ∈ L.D) (hd : d ∈ L.D) (hf : f ∈ L.D) (hg : g ∈ L.D) :
    let X := x+η*t*j
    let C := j*H c d f g X*(r₀+t^2*r₂)
    L.take C = η*j^2*((c*x^2+f)*r₂+η^2*c*j^2*r₀) ∧
    L.take (X*C) = η*j^2*((d*x^2+g)*r₂+η^2*d*j^2*r₀) := by
  let X := x+η*t*j
  let r := r₀+t^2*r₂
  have x2 : X^2 ∈ L.E := by
    dsimp [X]; rw [sq_add, mul_pow, mul_pow]
    exact L.E.add_mem (L.E.pow_mem hx _)
      (L.E.mul_mem (L.E.mul_mem (L.E.pow_mem (L.le he) _) L.t2) (L.E.pow_mem hj _))
  have rx : r ∈ L.E := L.E.add_mem (L.le hr) (L.E.mul_mem L.t2 (L.le hs))
  have af := L.E.add_mem (L.E.mul_mem (L.le hc) x2) (L.le hf)
  have bg := L.E.add_mem (L.E.mul_mem (L.le hd) x2) (L.le hg)
  constructor
  · calc
      _ = L.take (j*(x*(c*X^2+f)+(d*X^2+g))*r+η*t*j^2*(c*X^2+f)*r) := by
        dsimp [H,X,r]; congr 1; ring
      _ = _ := by
        rw [map_add, L.even _ (L.E.mul_mem (L.E.mul_mem hj
          (L.E.add_mem (L.E.mul_mem hx af) bg)) rx), zero_add]
        exact L.third_linear hx hj hr hs he hc hf
  · calc
      _ = L.take (j*(X^2*(c*X^2+f)+x*(d*X^2+g))*r+η*t*j^2*(d*X^2+g)*r) := by
        dsimp [H,X,r]; congr 1; ring
      _ = _ := by
        rw [map_add, L.even _ (L.E.mul_mem (L.E.mul_mem hj
          (L.E.add_mem (L.E.mul_mem x2 af) (L.E.mul_mem hx bg))) rx), zero_add]
        exact L.third_linear hx hj hr hs he hd hg

end VerticalQuintic
