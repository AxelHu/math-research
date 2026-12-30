module
public import CommutingLifts.CollisionsStartAction
public import CommutingLifts.CumulantsDifference

/-!
# The entire mixed difference, realized in the joint kernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Cube Cumulants.Cube.Vertex Cumulants.Cube.Box
open Equiv Module
open scoped Classical

namespace Staircase

variable {K V : Type*} [Field K] {n m : ℕ} {X : Box K n} {B : Box K (n+1)}


variable {M : Type*} [AddCommGroup M]
theorem difference_sub (f g : Vertex n → M) :
    difference (fun u => f u - g u) = difference f - difference g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [difference]
    rw [← ih]
    exact congrArg difference (funext fun _ => by abel)

theorem by_sides (f : Vertex (n+1) → M) :
    difference f = difference (fun u => f (bit false u)) - difference (fun u => f (bit true u)) := by
  rw [difference]
  exact difference_sub _ _

namespace Action

variable [Fintype V] [CharZero K] {a : Fin m → ℕ}

/-- The alternating sum is precisely the character of a joint kernel.
A bit is set when the corresponding change has been removed. -/
theorem score (A : Action V X) (hs : X.Commutes) (hr : Resolved X) (ha : Antitone a) :
    difference (fun u => Types.score (A.atV u) a) = Types.score A.start a := by
  induction n with
  | zero =>
    have := A.start_finite
    have := A.finite nil
    exact (Types.equivalent A.read_hom (read_bijective X) ha).symm
  | succ n ih =>
    rw [Resolved] at hr
    have := A.start_finite
    have := (A.side false).start_finite
    have := (A.side true).start_finite
    rw [by_sides]
    refine (congrArg₂ (· - ·) (ih (A.side false) (side_commutes hs false) (hr.2 false))
      (ih (A.side true) (side_commutes hs true) (hr.2 true))).trans ?_
    exact (Types.score_exact A.lower (A.across hs) lower_injective
      (initial_exact hs) (initial_surjective hs hr.1) ha).symm

theorem positive (A : Action V X) (hs : X.Commutes) (hr : Resolved X) (ha : Antitone a) :
    0 ≤ difference (fun u => Types.score (A.atV u) a) := by
  have := A.start_finite
  rw [A.score hs hr ha]
  exact Types.positive _ ha

end Action
end Staircase

end Collisions

end
end CommutingLifts
