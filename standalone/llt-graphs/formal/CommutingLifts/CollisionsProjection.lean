module
public import CommutingLifts.CollisionsGlue

/-!
# The alternating projection and exact division commute with external products
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)


theorem sign_irrel {U : Type*} (u : Perm U) {a b : DecidableEq U} {fa fb : Fintype U} :
    @Perm.sign U a fa u = @Perm.sign U b fb u := by
  rw [Subsingleton.elim a b,Subsingleton.elim fa fb]

variable (x : Word (g.Region p) L → MvPolynomial (g.Region p) K)
    (y : Word (g.Region (Outside p)) L → MvPolynomial (g.Region (Outside p)) K)

omit [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    [IsDomain K] [UniqueFactorizationMonoid K] in
theorem alternate (w : Word V L) :
    g.alt (Stock.all _ _) (glue g p x y) w =
      inc ((part g p).alt (Stock.all _ _) x (cut g p w)) *
      inc ((part g (Outside p)).alt (Stock.all _ _) y (cut g (Outside p) w)) := by
  rw [g.expand,rewrite_sum g p,Grid.expand,Grid.expand,map_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [glue,(cut_both g p w u v).1,(cut_both g p w u v).2,map_mul,column,column]
  erw [sign (side g p) u v,Units.val_mul,Int.cast_mul,map_mul,map_mul,map_mul]
  simp only [inc,rename_C]
  rw [mul_mul_mul_comm]
  congr 5 <;> exact sign_irrel _

omit [Fintype T] [LinearOrder L] [Fintype L] in
theorem project
    (hx : (Stock.all _ _).Spl ((part g p).graph ⊥) x)
    (hy : (Stock.all _ _).Spl ((part g (Outside p)).graph ⊥) y)
    (w : Word V L) :
    g.project (Stock.all _ _) (glue g p x y) w =
      inc ((part g p).project (Stock.all _ _) x (cut g p w)) *
      inc ((part g (Outside p)).project (Stock.all _ _) y (cut g (Outside p) w)) := by
  rw [Grid.project,alternate,(part g p).recover _ ((part g p).internal_dvd _ hx _),
    (part g (Outside p)).recover _ ((part g (Outside p)).internal_dvd _ hy _),
    map_mul,map_mul,mul_mul_mul_comm,← denominator,g.cancel,map_mul,diagram,diagram]
  rfl

end Split

end Collisions

end
end CommutingLifts
