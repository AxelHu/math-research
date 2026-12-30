module

public import PriceRectangle.Central
public import PriceParity.Twin

/-! The rectangle comparison is exactly the bilateral condition with
an affine identification. Both directions keep the second map and
translation fixed. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I Y}
  {P Q : X ≃ₗ[K] Y} {b : I → Y} {A : End K X}

theorem polar_chart (g : Phase I Y) (Q : X →ₗ[K] Y) (b : I → Y) (x y : Route L U X) :
    polar (affine g Q b) x y = polar (translate g b) (post Q x) (post Q y) := by
  simp only [polar,val_affine,map_add]
  rfl

/-- In the chart given by Q, the precomposition on the first slot is
P inverse times Q. Its displacement has central image automatically. -/
theorem correction_bilateral (h : Correction L (record f g P.toLinearMap Q.toLinearMap b)) :
    Bilateral L f (affine g Q.toLinearMap b)
      (P.symm.toLinearMap.comp Q.toLinearMap - 1) := by
  have hi : Independent L f (translate g b) P.toLinearMap Q.toLinearMap :=
    correction_iff_independent.mp h
  constructor
  · rw [add_sub_cancel,End.isUnit_iff]
    exact (Q.trans P.symm).bijective
  · have hi' : Independent L (translate g b) f P.symm.toLinearMap Q.symm.toLinearMap :=
      hi.reverse
    have hs := hi'.small.comp Q.toLinearMap
    rwa [LinearMap.sub_comp,LinearEquiv.symm_comp] at hs
  · intro W _ _ x y
    rw [polar_chart,post_sub,post_one,add_sub_cancel,post_comp,hi,post_inverse]

/-- A unit in a bilateral witness restores independent invertible maps.
The comparison keeps the supplied chart and its actual translation. -/
theorem bilateral_correction (h : Bilateral L f (affine g Q.toLinearMap b) A) :
    ∃ P : X ≃ₗ[K] Y, Correction L (record f g P.toLinearMap Q.toLinearMap b) := by
  let T := LinearEquiv.ofBijective (1+A) ((End.isUnit_iff _).mp h.unit)
  refine ⟨T.symm.trans Q,correction_iff_independent.mpr ?_⟩
  intro W _ _ x y
  have he := h.act (post T.symm.toLinearMap x) y
  have hr : post T.symm.toLinearMap x + post A (post T.symm.toLinearMap x) = x :=
    post_inverse T x
  rw [hr,polar_chart] at he
  exact he.symm

theorem fixed_chart_iff (Q : X ≃ₗ[K] Y) (b : I → Y) :
    (∃ P : X ≃ₗ[K] Y, Correction L (record f g P.toLinearMap Q.toLinearMap b)) ↔
      ∃ A : End K X, Bilateral L f (affine g Q.toLinearMap b) A := by
  constructor
  · rintro ⟨P,h⟩
    exact ⟨_,correction_bilateral h⟩
  · rintro ⟨A,h⟩
    exact bilateral_correction h

def RecordEq (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (P Q : X ≃ₗ[K] Y) (b : I → Y),
    Correction L (record f g P.toLinearMap Q.toLinearMap b)

theorem record_iff_bilateral :
    RecordEq L f g ↔
      ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : End K X),
        Bilateral L f (affine g Q.toLinearMap b) A := by
  constructor
  · rintro ⟨P,Q,b,h⟩
    exact ⟨Q,b,_,correction_bilateral h⟩
  · rintro ⟨Q,b,A,h⟩
    obtain ⟨P,hP⟩ := bilateral_correction h
    exact ⟨P,Q,b,hP⟩

theorem record_of_affine (h : AffineEq L f g) : RecordEq L f g := by
  obtain ⟨P,b,h⟩ := h
  refine ⟨P,P,b,correction_iff_independent.mpr ?_⟩
  intro W _ _ x y
  rw [polar_pull h,polar_chart]

end PhasePrices.Rectangle
