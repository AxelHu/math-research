module

public import PriceRectangle.Bilateral
public import PriceParity.Affine

/-! Record comparison is an equivalence compatible with sums. One can
move the translation along the first slot, even when the two linear
maps differ. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I Y} {h : Phase I Z}
  {P Q : X →ₗ[K] Y} {R S : Y →ₗ[K] Z} {b : I → Y}

/-- A translation of the first phase is absorbed in the first slot. -/
theorem Independent.shift (e : Independent L f g P Q) (t : I → X) :
    Independent L (translate f t) (translate g (P ∘ t)) P Q := by
  intro W _ _ x y
  change polar (affine f (LinearMap.id (R := K)) t) x y =
    polar (affine g (LinearMap.id (R := K)) (P ∘ t)) (post P x) (post Q y)
  rw [polar_shift,polar_shift,e,e,map_add,post_fixed]
  rfl

theorem Independent.comp (e : Independent L f g P Q) (k : Independent L g h R S) :
    Independent L f h (R.comp P) (S.comp Q) := by
  intro W _ _ x y
  rw [e,k,post_comp,post_comp]

theorem record_iff_independent :
    RecordEq L f g ↔ ∃ (P Q : X ≃ₗ[K] Y) (b : I → Y),
      Independent L f (translate g b) P.toLinearMap Q.toLinearMap := by
  simp only [RecordEq,correction_iff_independent]

theorem RecordEq.refl (L : J → I → K) (f : Phase I X) : RecordEq L f f :=
  record_of_affine (.refl L f)

theorem RecordEq.symm (e : RecordEq L f g) : RecordEq L g f := by
  obtain ⟨P,Q,t,k⟩ := record_iff_independent.mp e
  have hk : Independent L (translate g t) f P.symm.toLinearMap Q.symm.toLinearMap :=
    Independent.reverse k
  refine record_iff_independent.mpr ⟨P.symm,Q.symm,P.symm.toLinearMap ∘ (-t),?_⟩
  rw [← translate_back g t]
  exact hk.shift (-t)

theorem RecordEq.trans (e : RecordEq L f g) (d : RecordEq L g h) : RecordEq L f h := by
  obtain ⟨P,Q,t,k⟩ := record_iff_independent.mp e
  obtain ⟨R,S,v,r⟩ := record_iff_independent.mp d
  refine record_iff_independent.mpr ⟨P.trans R,Q.trans S,R.toLinearMap ∘ t + v,?_⟩
  have he : translate h (R.toLinearMap ∘ t + v) =
      translate (translate h v) (R.toLinearMap ∘ t) := by
    funext x
    rw [translate,translate,translate,add_assoc]
  rw [he]
  intro W _ _ x y
  rw [k]
  exact Independent.shift r t _ _

variable {V : Type u} [AddCommGroup V] [Module K V] {l : Phase I V}

theorem RecordEq.join (e : RecordEq L f g) (d : RecordEq L h l) :
    RecordEq L (together f h) (together g l) := by
  obtain ⟨P,Q,t,k⟩ := record_iff_independent.mp e
  obtain ⟨R,S,v,r⟩ := record_iff_independent.mp d
  refine record_iff_independent.mpr
    ⟨P.prodCongr R,Q.prodCongr S,fun i => (t i,v i),?_⟩
  intro W _ _ x y
  change polar (together f h) x y =
    polar (together (translate g t) (translate l v)) _ _
  rw [polar_together,polar_together,k,r]
  rfl

end PhasePrices.Rectangle
