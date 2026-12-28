module
public import CommutingLifts.CumulantsRefined

/-!
# HHL expansions in q, by individual descent sets or by major index
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Polynomial
attribute [local instance] ChainWeight.partType
variable [LinearOrder T] [Fintype T] [Fintype L] {s : ℕ}

/-- Coefficient of the given inventory and a specified collection of
labeled descent sets. Each block uses the induced list of columns,
so that only the attacks and arms inside its own block contribute. -/
def hhl (c : T → Clr s) (u : Box h → L) (P : Mask h → Prop) : ℤ[X] :=
  ∑ π : Part s, Series.mu π • ∑ x : (inventory u).Word,
    let w := (inventory u).read x
    if P (desc w) then (X : ℤ[X]) ^ score c π w (desc w) else 0

/-- A single coefficient in t of the HHL-defined modified Macdonald
cumulant before division by (q-1)^s. In the usual application h is
the weakly decreasing list of column heights, with ties ordered by
color. The identity also holds for nonmonotone lists. -/
def macdonald (c : T → Clr s) (u : Box h → L) (k : ℕ) : ℤ[X] :=
  hhl c u (fun m => major m = k)

theorem expansion (c : T → Clr s) (u : Box h → L) (P : Mask h → Prop) :
    hhl c u P = ∑ m : Mask h, if P m then refined c u m else 0 := by
  unfold hhl refined
  conv_rhs => arg 2; ext m; rw [ite_sum_zero]
  rw [sum_comm (s := (univ : Finset (Mask h)))]
  refine sum_congr rfl fun π _ => ?_
  rw [← Fintype.sum_fiberwise (fun x => desc ((inventory u).read x)),smul_sum]
  apply sum_congr rfl
  intro m _
  by_cases he : P m
  · rw [ite_eq_left he]
    refine congrArg (Series.mu π • ·) (sum_congr rfl fun x _ => ?_)
    dsimp only
    rw [x.property,ite_eq_left he]
  · rw [ite_eq_right he]
    rw [sum_eq_zero,smul_zero]
    intro x _
    dsimp only
    rw [x.property,ite_eq_right he]

theorem labeled (c : T → Clr s) (u : Box h → L) (m : Mask h) :
    hhl c u (· = m) = (m.setup c).alternating u := by
  rw [expansion,refine_eq]
  simp

theorem by_major (c : T → Clr s) (u : Box h → L) (k : ℕ) :
    macdonald c u k =
      ∑ m : Mask h, if major m = k then (m.setup c).alternating u else 0 := by
  rw [macdonald,expansion]
  refine sum_congr rfl fun m _ => ?_
  by_cases e : major m = k <;> simp [e,refine_eq]

end Ribbon

end Cumulants

end
end CommutingLifts
