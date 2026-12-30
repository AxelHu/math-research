module
public import CommutingLifts.BicumulantsIntrinsic

/-!
# Finite coefficient matrices in complementary weights
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix

namespace Word
variable {B G : Type*} [Fintype B]

abbrev Piece (B G : Type*) [Fintype B] (d : Bi) := {u : Word B G // u.wt = d}

theorem bounded {d : Bi} (u : Piece B G d) (i : B) :
    u.val.exp i ≤ d := by
  have h : u.val.wt = d := u.property
  apply le_trans _ h.le
  rw [wt,Prod.le_def,Prod.fst_sum,Prod.snd_sum]
  exact ⟨single_le_sum (f := fun i => (u.val.exp i).1) (by intros; omega) (mem_univ _),
    single_le_sum (f := fun i => (u.val.exp i).2) (by intros; omega) (mem_univ _)⟩

instance pieceFinite [Fintype G] (d : Bi) : Finite (Piece B G d) := by
  let e : Piece B G d → (B → G) × (B → Set.Iic d) :=
    fun u => (u.val.whereTo,fun i => ⟨u.val.exp i,bounded u i⟩)
  apply Finite.of_injective e
  intro u v he
  have h1 : u.val.whereTo = v.val.whereTo := congrArg Prod.fst he
  have h2 : u.val.exp = v.val.exp := funext fun i =>
    congrArg (fun x : (B → G) × (B → Set.Iic d) => (x.2 i).val) he
  apply Subtype.ext
  cases u with
  | mk u hu =>
    cases v with
    | mk v hv =>
      cases u
      cases v
      simp_all only

instance pieceType [Fintype G] (d : Bi) : Fintype (Piece B G d) := Fintype.ofFinite _

end Word

namespace Packed
open Convolution
variable {B G K I J : Type*} [Fintype B] [Field K]
  (D : Packed B G) (c : Perm B → K)

variable [Fintype G] (d : Bi)

abbrev Cols := Word.Piece B G d

abbrev Rows := Word.Piece B G (D.bidegree - d)

def table : Matrix (D.Rows d) (Cols (B := B) (G := G) d) K :=
  D.gram c Subtype.val Subtype.val

theorem table_rank : D.mult c d = (D.table c d).rank := by
  let m := (D.table c d).rank
  have hg : IsGreatest (D.sizes c d) m := by
    constructor
    · obtain ⟨r,t,h⟩ := Square.witness (D.table c d) (N := Fin m) (by rw [Fintype.card_fin])
      exact ⟨fun i => (r i).val,fun i => (t i).val,fun i => (t i).property,same_det h⟩
    · rintro n ⟨u,v,hv,h⟩
      have hu (i) : (u i).wt = D.bidegree - d := by
        obtain ⟨j,hj⟩ := D.in_row c u v (same_det h) i
        rw [← hj,hv]
        ext <;> simp
      let r (i) : D.Rows d := ⟨u i,hu i⟩
      let t (j) : Word.Piece B G d := ⟨v j,hv j⟩
      have he : (D.gram c u v).rank ≤ m := (D.table c d).rank_submatrix_le r t
      rwa [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at he
  exact hg.csSup_eq

end Packed

end Bicumulants

end
end CommutingLifts
