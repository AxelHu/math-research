module
public import CommutingLifts.EndpointFusionDefect
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Characters on every overlap stratum and marked multiplicities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Rank

variable {R : Type*} [CommSemiring R]

def branch (P x y z w : R) (r p c d u : ℕ) :=
  P^p * x^(c-u) * y^(d-c+u) * z^u * w^(r-d-u)

def mult (P x y w : R) (r p c d j : ℕ) :=
  P^(p+j) * x^(c-j) * y^(d-c) * w^(r-d-j)

/-- x,y,z,w correspond to the types 11,01,10,00. The proof works
in the semiring of actual characters with the short exchange identity. -/
theorem expand (P x y z w : R) (he : y*z = P+x*w)
    (r p c d u : ℕ) (hu : u ≤ min c (r-d)) :
    branch P x y z w r p c d u =
      ∑ j ∈ range (min c (r-d)+1), mult P x y w r p c d j * u.choose j := by
  have hb : branch P x y z w r p c d u =
      P^p * x^(c-u) * y^(d-c) * w^(r-d-u) * (P+x*w)^u := by
    unfold branch
    rw [← he, mul_pow, pow_add]
    ring
  rw [hb, add_pow, mul_sum]
  refine Eq.trans ?_ (sum_subset (f := fun j ↦ mult P x y w r p c d j * (u.choose j : R))
    (show range (u+1) ⊆ range (min c (r-d)+1) from range_mono (by omega)) ?_)
  · refine sum_congr rfl fun j hj => ?_
    have hju : j ≤ u := by simpa using hj
    unfold mult
    rw [mul_pow, show c-j = c-u+(u-j) by omega, show r-d-j = r-d-u+(u-j) by omega,
      pow_add, pow_add, pow_add]
    ring
  · intro j _ hj
    have hj' : u < j := by simp only [mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hj']

theorem step (P x y z w : R) (he : y*z = P+x*w)
    (r p c d u : ℕ) (hu : u < min c (r-d)) (hc : c ≤ d) :
    branch P x y z w r p c d (u+1) =
      branch P x y z w r p c d u +
      branch P x y z w (r-2) (p+1) (c-1) (d-1) u := by
  have ht : c - u = c - (u+1) + 1 := by omega
  have hw : r-d-u = r-d-(u+1)+1 := by omega
  unfold branch
  rw [show c-1-u = c-(u+1) by omega, show d-1-(c-1) = d-c by omega,
    show r-2-(d-1)-u = r-d-(u+1) by omega,
    show d-c+(u+1) = d-c+u+1 by omega, ht, hw]
  simp only [pow_succ]
  calc
    _ = P^p*x^(c-(u+1))*y^(d-c+u)*z^u*w^(r-d-(u+1))*(y*z) := by ring
    _ = _ := by rw [he]; ring

theorem smaller (P x y z w : R) (r p c d j : ℕ)
    (hj : j ≤ min c (r-d)) (hc : c ≤ d) :
    mult P x y w r p c d j =
      branch P x y z w (r-2*j) (p+j) (c-j) (d-j) 0 := by
  simp only [branch, mult, pow_zero, mul_one, Nat.sub_zero, Nat.add_zero]
  rw [show d-j-(c-j) = d-c by omega, show r-2*j-(d-j) = r-d-j by omega]

theorem marks {ι : Type*} [DecidableEq ι] (C D : Finset ι) (j : ℕ) :
    (powersetCard j (C \ D)).card = (C.card - (C ∩ D).card).choose j := by
  have hi : C \ D = C \ (C ∩ D) := by ext; simp
  rw [card_powersetCard, hi, card_sdiff_of_subset inter_subset_left]

end Rank

end EndpointFusion

end
end CommutingLifts
