module
public import CommutingLifts.CollisionsCross

/-!
# Splitting unrestricted letter assignments and column permutation sums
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


omit [Fintype T] [Fintype C] in
theorem rewrite_sum {R : Type*} [AddCommMonoid R] (f : Perm V → R) :
    (∑ τ ∈ g.group, f τ) =
    ∑ u ∈ (part g p).group, ∑ v ∈ (part g (Outside p)).group,
      f (both (side g p) u v) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun z _ => both (side g p) z.1 z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun z h => (perms g p _ _).mpr (mem_product.mp h)
  · exact fun _ _ _ _ h => both_inj (side g p) h
  · intro τ hτ
    have h (v : V) : side g p (τ v) ↔ side g p v := by
      rw [side,side,Grid.tag,Grid.tag,(g.member τ).mp hτ v]
    let u := τ.subtypePerm h
    let v := τ.subtypePerm (p := Outside (side g p)) (fun w => not_congr (h w))
    have he : both (side g p) u v = τ := by
      ext i
      by_cases hi : side g p i
      · exact both_in _ u v ⟨i,hi⟩
      · exact both_out _ u v ⟨i,hi⟩
    exact ⟨(u,v),mem_product.mpr ((perms g p _ _).mp (he.symm ▸ hτ)),he⟩

abbrev Word (V L : Type*) := (Stock.all V L).Word

def word {U M : Type*} (f : U → M) : Word U M := ⟨toLex f,trivial⟩

def raw {U M : Type*} (w : Word U M) := (Stock.all U M).read w

def cut (w : Word V L) : Word (g.Region p) L :=
  word (fun i => raw w i.val)

def paste (x : Word (g.Region p) L) (y : Word (g.Region (Outside p)) L) : Word V L :=
  word (combine (side g p) (raw x) (raw y))

omit [Fintype T] [Fintype C] [Fintype V] [LinearOrder L] [Fintype L] in
theorem cut_paste (x : Word (g.Region p) L) (y : Word (g.Region (Outside p)) L) :
    cut g p (paste g p x y) = x := by
  apply Subtype.ext
  exact congrArg toLex (funext (combine_in (side g p) (raw x) (raw y)))

omit [Fintype T] [Fintype C] [Fintype V] [LinearOrder L] [Fintype L] in
theorem cut_other (x : Word (g.Region p) L) (y : Word (g.Region (Outside p)) L) :
    cut g (Outside p) (paste g p x y) = y := by
  apply Subtype.ext
  exact congrArg toLex (funext (combine_out (side g p) (raw x) (raw y)))

omit [Fintype T] [Fintype C] [Fintype V] [LinearOrder L] [Fintype L] in
theorem paste_cut (w : Word V L) :
    paste g p (cut g p w) (cut g (Outside p) w) = w := by
  apply Subtype.ext
  apply congrArg toLex
  funext i
  change combine (side g p) (fun j => raw w j.val) (fun j => raw w j.val) i = raw w i
  unfold combine
  split <;> rfl

omit [Fintype T] [Fintype C] [Fintype V] [LinearOrder L] [Fintype L] in
theorem cut_both (w : Word V L) (u : Perm (g.Region p)) (v : Perm (g.Region (Outside p))) :
    cut g p ((Stock.all V L).act w (both (side g p) u v)) =
      (Stock.all _ _).act (cut g p w) u ∧
    cut g (Outside p) ((Stock.all V L).act w (both (side g p) u v)) =
      (Stock.all _ _).act (cut g (Outside p) w) v := by
  constructor
  · exact Subtype.ext (congrArg toLex (funext
      (fun i : g.Region p => congrArg (raw w) (both_in (side g p) u v i))))
  · exact Subtype.ext (congrArg toLex (funext
      (fun i : g.Region (Outside p) => congrArg (raw w) (both_out (side g p) u v i))))

end Split

end Collisions

end
end CommutingLifts
