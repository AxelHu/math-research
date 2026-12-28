module
public import CommutingLifts.CumulantsLocal

/-!
# The double-root obstruction is removed by a six-term alternant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Finset MvPolynomial Differences
open scoped Classical

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [CommRing K]
    (A : Stock V L) {E : V → V → Prop} {w : A.Word}
    {f : A.Word → MvPolynomial V K} {i j k : V}

variable [IsDomain K] [UniqueFactorizationMonoid K]

/-- The only double root after contraction is a descending triangle.
Its missing value is supplied by the alternating sum of the other
five. Pairwise consistency alone would only give one power here. -/
theorem double (hf : A.Lower E w f) (h : i < j) (t : j < k)
    (hl : E i j) (hr : E j k) (hs : E i k) (hi : A.read w j < A.read w i)
    (hj : A.read w k < A.read w j)
    (hv : X i - X j ∣ A.val w f (swap i j))
    (hu : X i - X k ∣ A.val w f (swap i k)) :
    ρ j k (X i - X j) * ρ j k (X i - X k) ∣ ρ j k (A.val w f (swap j k)) := by
  let F := A.val w f
  let l := swap i j
  let r := swap j k
  let s := swap i k
  let H := F l + F r + F s - F (l*r) - F (r*l)
  obtain ⟨a,b,c,d,e⟩ := A.hexagon hf h t hl hr hi hj
  obtain ⟨e₁,e₂⟩ := e hs
  have hl' : X i - X j ∣ H := by
    have he : H = F l + (F r - F (r*l)) + (F s - F (l*r)) := by unfold H; ring
    rw [he]
    exact dvd_add (dvd_add hv a) b
  have hs' : X i - X k ∣ H := by
    have he : H = F s + (F l - F (r*l)) + (F r - F (l*r)) := by unfold H; ring
    rw [he]
    exact dvd_add (dvd_add hu e₁) e₂
  have hr' : X j - X k ∣ H - F r := by
    have he : H - F r = (F l - F (l*r)) + (F s - F (r*l)) := by unfold H; ring
    rw [he]
    exact dvd_add c d
  have hc : IsRelPrime (X i - X j : MvPolynomial V K) (X i - X k) :=
    separate _ _ _ _ h.ne (h.trans t).ne (by grind) (by grind)
  have hd := map_dvd (ρ j k) (hc.mul_dvd hl' hs')
  have he := collapse.mp hr'
  rw [map_sub,sub_eq_zero] at he
  rw [map_mul,he] at hd
  exact hd

end Stock

end Cumulants

end
end CommutingLifts
