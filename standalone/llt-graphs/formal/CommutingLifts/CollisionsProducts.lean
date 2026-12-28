module
public import CommutingLifts.CollisionsWords
public import CommutingLifts.CollisionsCount
public import CommutingLifts.CollisionsEvaluate

/-!
# Independent product bases at regular scalar parameters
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


open Bridge Filtered

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem homogeneous_inc {U : Type*} {a : U → Prop} {r : MvPolynomial (Subtype a) K}
    {n : ℕ} (h : r.IsHomogeneous n) : (inc r).IsHomogeneous n := by
  have he : homogeneousComponent n (inc r) = inc r := by
    rw [inc,← rename_homogeneousComponent,homogeneousComponent_eq_self h]
  exact he ▸ homogeneousComponent_isHomogeneous n (inc r)

variable {g} (D : g.Setting s) (π : Part s)

abbrev mat (u : T → K) (L : Type*) [LinearOrder L] [Fintype L] :=
  scalar D (Stock.all V L) u π

abbrev atMost (u : T → K) (L : Type*) [LinearOrder L] [Fintype L] :=
  levels D (Stock.all V L) u π

def crossed {I J : Type*} (P : Matrix (Word (g.Region p) L) I K)
    (Q : Matrix (Word (g.Region (Outside p)) L) J K) : Matrix (Word V L) (I × J) K :=
  Matrix.of fun w z => P (cut g p w) z.1 * Q (cut g (Outside p) w) z.2

omit [Fintype T] [Fintype V] [Fintype C] [Fintype L] [LinearOrder L]
    [IsDomain K] [UniqueFactorizationMonoid K] in
theorem cross_injective {I J : Type*} [Fintype I] [Fintype J]
    {P : Matrix (Word (g.Region p) L) I K}
    {Q : Matrix (Word (g.Region (Outside p)) L) J K}
    (hp : Function.Injective P.mulVec) (hq : Function.Injective Q.mulVec) :
    Function.Injective (crossed p P Q).mulVec := by
  intro x y h
  apply product_injective P Q hp hq
  funext w
  have he := congrFun h (paste g p w.1 w.2)
  simp only [crossed,Matrix.mulVec,dotProduct,Matrix.of_apply,cut_paste,cut_other] at he
  exact he

def together (u : T → K) (L : Type*) [LinearOrder L] [Fintype L] :=
  crossed p (mat (restrict p D) π (u ∘ Subtype.val) L)
    (mat (restrict (Outside p) D) π (u ∘ Subtype.val) L)

def costs {L : Type*} [LinearOrder L]
    (z : Index (part g p) L × Index (part g (Outside p)) L) :=
  weight (restrict p D) π z.1 + weight (restrict (Outside p) D) π z.2

theorem external_degree (hc : Function.Injective D.c) (i : Index (part g p) L)
    (j : Index (part g (Outside p)) L) (w : Word V L) :
    (external g p ((frame (restrict p D) (Stock.all _ L) K π).col i)
      ((frame (restrict (Outside p) D) (Stock.all _ L) K π).col j) w).IsHomogeneous
      (costs p D π (i,j)) := by
  unfold external costs
  apply IsHomogeneous.mul
  · exact homogeneous_inc (a := p) (frame_degree (restrict p D) (Stock.all _ L)
      (K := K) (inj p D hc) π (cut g p w) i)
  · exact homogeneous_inc (a := Outside p) (frame_degree (restrict (Outside p) D)
      (Stock.all _ L) (K := K) (inj (Outside p) D hc) π (cut g (Outside p) w) j)

end Split

end Collisions

end
end CommutingLifts
