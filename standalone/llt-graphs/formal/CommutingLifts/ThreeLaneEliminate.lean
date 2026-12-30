module
public import CommutingLifts.ThreeLaneTop
public import CommutingLifts.ThreeLaneNorm

/-!
# The one-step monic window over arbitrary commutative coefficient rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

open Polynomial

namespace Step

variable {R S : Type*} [CommRing R] [CommRing S]
variable {f : R →+* S} {x z : S} {K D T : R[X]} {U V : S[X]} {k d e : ℕ}

def guard (k : ℕ) (K : R[X]) : R[X] := if k = 0 then K else 1

theorem guarded (hx : eval x (K.map f) = 0) (hd : D.Monic)
    (h : D.map f ∣ (X - C x) * T.map f) (k : ℕ) :
    D.map (reduce f x k) ∣ (guard k K * T).map (reduce f x k) := by
  by_cases hk : k = 0
  · rw [guard, ite_eq_left hk]
    apply descend x k hd
    rw [Polynomial.map_mul]
    exact h.trans (mul_dvd_mul ((dvd_iff_isRoot.mpr hx)) (dvd_refl _))
  · rw [guard, ite_eq_right hk, one_mul]
    exact strip (Nat.pos_of_ne_zero hk) hd h

/-- D supplies the occupied slots before deletion, T bounds the remaining slots,
and K specifies the permitted roots. D has degree d+1, T has degree d+e.
The size of K is read in the parent, the factorizations in the child. -/
structure Data (f : R →+* S) (x z : S) (K D T : R[X]) (U V : S[X]) (d e : ℕ) : Prop where
  monK : K.Monic
  md : D.Monic
  mt : T.Monic
  root : eval x (K.map f) = 0
  cube : x ^ 3 = 0
  cycl : 1 + z + z ^ 2 = 0
  first : D.map f = (X - C x) * U
  second : T.map f = U * V
  normD : Normal z (D.map f) (d + 1)
  normT : Normal z (T.map f) (d + e)

/-- Each assertion is imposed in the quotient by the coefficient ideal.
No extension of scalars from this quotient to S is made. -/
structure Window (g : R →+* S) (K D T : R[X]) (k d e : ℕ) : Prop where
  index : k < K.natDegree
  ceiling : D.map g ∣ (guard k K * T).map g
  cap : D.map g ∣ (guard k K * (X^3)^d).map g
  complement : T.map g ∣ (D * (X^3)^e).map g
  last : K.natDegree = k+1 → K.map g ∣ D.map g

theorem window (a : Data f x z K D T U V d e) (h : lead f x k ≠ ⊤) :
    Window (reduce f x k) K D T k d e := by
  have hU : Normal z U d := by
    apply (Normal.linear a.cycl a.cube).remove
    rw [← a.first, add_comm 1]
    exact a.normD
  have hV : Normal z V e := hU.remove (a.second ▸ a.normT)
  refine ⟨index_lt h a.monK a.root, guarded a.root a.md ?_ k,
    guarded a.root a.md ?_ k, descend x k a.mt ?_, fun hs => full a.monK hs a.root ?_⟩
  · rw [a.first, a.second]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_right _ _)
  · rw [a.first, Polynomial.map_pow, Polynomial.map_pow, map_X]
    exact mul_dvd_mul (dvd_refl _) hU.dvd
  · rw [Polynomial.map_mul, a.first, a.second, Polynomial.map_pow, Polynomial.map_pow, map_X]
    exact mul_dvd_mul (dvd_mul_left _ _) hV.dvd
  · simp [a.first]

end Step

end ThreeLane

end
end CommutingLifts
