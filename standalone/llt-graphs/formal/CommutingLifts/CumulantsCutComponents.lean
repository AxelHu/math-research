module
public import CommutingLifts.CumulantsCutGrading

/-!
# All graded components of the cut presentation with the correct index shift
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Cochains Coordinate.PowerBox
open scoped Classical

variable {s k n N : ℕ} {I K : Type*} [LinearOrder I] [Fintype I]
    [CommRing K] [IsDomain K] (F : System K s I)
attribute [local instance] ChainWeight.partType ChainWeight.cellType

attribute [local instance] slots projective

open Degree MvPolynomial
variable (w : Part s → I → ℕ) (p q d : ℕ) (h : F.Graded w)

theorem forms_ext {a b : Module.Dual K F.Total}
    (he : ∀ i x, a (F.intoTotal w i h x) = b (F.intoTotal w i h x)) : a = b :=
  LinearMap.ext (F.total_induction w h (M := fun v => a v = b v)
    (by rw [map_zero,map_zero]) (fun x y hx hy => by rw [map_add,map_add,hx,hy]) he)

/-- Intrinsic degree q-p on the presented quotient: existence of a lift
homogeneous in the graded dual of the one-block module. -/
def HasDegree (z : F.Presented) := ∃ a : Forms K s I, sectionForm (w ⊤) p q a = a ∧
  Submodule.Quotient.mk a = z

theorem homogeneous_iff (z : F.Presented) :
    F.HasDegree w p q z ↔
    ∀ i, i+q+s ≠ p → ∀ x, F.presentation z (F.intoTotal w i h x) = 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩ i hi x
    rw [presentation_mk,← ha,F.pairCuts_degree,ite_eq_right hi]
  · intro hz
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨_,section_twice _ _ _ a,F.presentation.injective ?_⟩
    apply F.forms_ext w h
    intro i x
    rw [F.presentation_mk,F.pairCuts_degree]
    split
    · rfl
    · exact (hz i (by assumption) x).symm

include h in
theorem grade_outside (z : F.Presented) (hz : F.HasDegree w p q z) (hs : p < q+s) : z = 0 := by
  apply F.presentation.injective
  rw [map_zero]
  apply F.forms_ext w h
  exact fun i x => (F.homogeneous_iff w p q h z).mp hz i (by omega) x

def cutPiece (h : F.Graded w) : Submodule K F.Presented where
  carrier := {z | ∀ i, i ≠ d → ∀ x, F.presentation z (F.intoTotal w i h x) = 0}
  zero_mem' i _ x := by rw [map_zero,LinearMap.zero_apply]
  add_mem' {a b} ha hb i hi x := by
    rw [map_add,LinearMap.add_apply,ha i hi x,hb i hi x,add_zero]
  smul_mem' r a ha i hi x := by
    rw [map_smul,LinearMap.smul_apply,ha i hi x,smul_zero]

theorem cutPiece_iff (z : F.Presented) :
    z ∈ F.cutPiece w d h ↔ F.HasDegree w (d+s) 0 z := by
  rw [F.homogeneous_iff w _ _ h]
  simp only [cutPiece,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq,add_zero,ne_eq,add_left_inj]

def pairing (h : F.Graded w) :
    F.cutPiece w d h →ₗ[K] Module.Dual K (F.Top w d) :=
  (F.intoTotal w d h).dualMap.comp (F.presentation.toLinearMap.comp (F.cutPiece w d h).subtype)

theorem pairing_bijective : Function.Bijective (F.pairing w d h) := by
  constructor
  · intro z t he
    apply Subtype.ext
    apply F.presentation.injective
    apply F.forms_ext w h
    intro i x
    by_cases hi : i = d
    · subst i
      exact LinearMap.congr_fun he x
    · exact (z.property i hi x).trans (t.property i hi x).symm
  · intro f
    obtain ⟨a,ha,hf⟩ := F.dual_representative w d h f
    exact ⟨⟨Submodule.Quotient.mk a,(F.cutPiece_iff w d h _).mpr ⟨a,ha,rfl⟩⟩,
      LinearMap.ext hf⟩

def gradedPresentation (h : F.Graded w) :
    F.cutPiece w d h ≃ₗ[K] Module.Dual K (F.Top w d) :=
  LinearEquiv.ofBijective _ (F.pairing_bijective w d h)

end Restrictions.System

end Cumulants

end
end CommutingLifts
