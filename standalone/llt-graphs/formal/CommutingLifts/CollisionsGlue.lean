module
public import CommutingLifts.CollisionsRows
public import CommutingLifts.CollisionsFactors

/-!
# External products of word splines across a cut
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


/-- No retained edge can cross from one side to the other. -/
def Preserves {A : Type*} (b : A → Prop) (E : Setoid A) :=
  ∀ i j, E i j → (b i ↔ b j)

omit [Fintype T] [Fintype C] [Fintype V] [LinearOrder L] [Fintype L] in
theorem swap_inside (w : Word V L) (u v : g.Region p) :
    cut g p ((Stock.all V L).act w (swap u.val v.val)) =
      (Stock.all _ _).act (cut g p w) (@swap _ LinearOrder.toDecidableEq u v) := by
  let _ : DecidableEq (g.Region p) := LinearOrder.toDecidableEq
  apply Subtype.ext
  apply congrArg toLex
  funext i
  change raw w (swap u.val v.val i.val) = raw w (swap u v i).val
  by_cases hu : i = u
  · simp [hu]
  by_cases hv : i = v
  · simp [hv]
  rw [swap_apply_of_ne_of_ne (mt Subtype.ext hu) (mt Subtype.ext hv),
    swap_apply_of_ne_of_ne hu hv]

omit [Fintype T] [Fintype C] [Fintype V] [LinearOrder L] [Fintype L] in
theorem swap_outside (w : Word V L) (u v : V) (hu : ¬ p (g.tag u)) (hv : ¬ p (g.tag v)) :
    cut g p ((Stock.all V L).act w (swap u v)) = cut g p w := by
  apply Subtype.ext
  apply congrArg toLex
  funext i
  change raw w (swap u v i.val) = raw w i.val
  rw [swap_apply_of_ne_of_ne (fun h : i.val = u => hu (h ▸ i.property))
    (fun h : i.val = v => hv (h ▸ i.property))]

def glue (x : Word (g.Region p) L → MvPolynomial (g.Region p) K)
    (y : Word (g.Region (Outside p)) L → MvPolynomial (g.Region (Outside p)) K)
    (w : Word V L) := inc (x (cut g p w)) * inc (y (cut g (Outside p) w))

abbrev subRelation (B : Setoid T) := Setoid.comap (Subtype.val : Subtype p → T) B

omit [Fintype T] [Fintype C] [Fintype V] [LinearOrder L] [Fintype L]
    [IsDomain K] [UniqueFactorizationMonoid K] in
theorem spline (B : Setoid T) (hb : Preserves p B)
    {x : Word (g.Region p) L → MvPolynomial (g.Region p) K}
    {y : Word (g.Region (Outside p)) L → MvPolynomial (g.Region (Outside p)) K}
    (hx : (Stock.all _ _).Spl ((part g p).graph (subRelation p B)) x)
    (hy : (Stock.all _ _).Spl ((part g (Outside p)).graph (subRelation (Outside p) B)) y) :
    (Stock.all V L).Spl (g.graph B) (glue g p x y) := by
  intro u v e w
  have h := hb _ _ e.2
  by_cases hu : p (g.tag u)
  · have hv := h.mp hu
    let i : g.Region p := ⟨u,hu⟩
    let j : g.Region p := ⟨v,hv⟩
    rw [glue,glue,swap_inside g p w i j,swap_outside g (Outside p) w u v (not_not.mpr hu)
      (not_not.mpr hv),← sub_mul,← map_sub]
    have he := map_dvd inc (hx i j e (cut g p w))
    rw [map_sub,inc,rename_X,rename_X] at he
    exact dvd_mul_of_dvd_left he _
  · have hv := mt h.mpr hu
    let i : g.Region (Outside p) := ⟨u,hu⟩
    let j : g.Region (Outside p) := ⟨v,hv⟩
    rw [glue,glue,swap_inside g (Outside p) w i j,swap_outside g p w u v hu hv,
      ← mul_sub,← map_sub]
    have he := map_dvd inc (hy i j e (cut g (Outside p) w))
    rw [map_sub,inc,rename_X,rename_X] at he
    exact dvd_mul_of_dvd_right he _

end Split

end Collisions

end
end CommutingLifts
