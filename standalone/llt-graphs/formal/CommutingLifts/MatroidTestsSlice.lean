module
public import CommutingLifts.MatroidTestsStars

/-!
# A single linear substitution for every family of a given rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions MvPolynomial Coordinate

/-- At any ideal not containing all the parameters, the equality
partition is bounded by a partition of graphic rank strictly less than d. -/
structure Slice (K : Type*) [Field K] (s d : ℕ) where
  z : Clr s → Pol K d
  zero : z none = 0
  inj : Function.Injective z
  degree : ∀ i, (z i).IsHomogeneous 1
  small : ∀ (J : Ideal (Pol K d)) t, X t ∉ J →
    ∃ p : Part s, s+1 < blocks p + d ∧ ∀ i j, z i - z j ∈ J → p i j

namespace Slice

open Parameters
variable {K : Type*} [Field K] {s d : ℕ}

theorem exists_slice (K : Type*) [Field K] [Infinite K] (s : ℕ) (hd : 0 < d) :
    Nonempty (Slice K s d) := by
  obtain ⟨y, hy, hinj⟩ := generic K s (⟨0,hd⟩ : Fin d)
  refine ⟨fun i => line y i - line y none, sub_self _, ?_, ?_, ?_⟩
  · intro i j he
    exact distinct _ _ hinj (sub_left_inj.mp he)
  · intro i
    exact (linear_form _ _).sub (linear_form _ _)
  · intro J t ht
    let p := Setoid.ker (fun i => Ideal.Quotient.mk J (line y i))
    have hp (i j) : p i j ↔ line y i - line y j ∈ J := by
      rw [Setoid.ker_def]
      exact Ideal.Quotient.eq
    refine ⟨p, ?_, fun i j h => (hp i j).mpr ?_⟩
    · by_contra! hle
      obtain ⟨a, ha⟩ := stars p hle
      exact ht (pin y a (hy a) J (fun i => (hp _ _).mp (ha i)) t)
    · rwa [sub_sub_sub_cancel_right] at h

variable (S : Slice K s d)

def subst : Pol K s →ₐ[K] Pol K d := aeval (fun i => S.z (some i))

theorem map_color (i : Clr s) : S.subst (color i) = S.z i := by
  cases i with
  | none => rw [color, map_zero, S.zero]
  | some i => rw [color, subst, aeval_X]

theorem map_slice (a n : ℕ) (p : Pol K s) :
    Degree.slice a n (S.subst p) = S.subst (Degree.slice a n p) := by
  exact (Degree.specialize _ (fun i => S.degree (some i)) p a n).symm

end Slice

end MatroidTests

end
end CommutingLifts
