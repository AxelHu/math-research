module
public import CommutingLifts.CumulantsCutCells

/-!
# The dual is the one-block module of forms modulo two-block transposes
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

abbrev Forms (K : Type*) [CommRing K] (s : ℕ) (I : Type*) :=
  Module.Dual (Pol K s) (I → Pol K s)

/-- Sum of the images of the transposes of the two-block maps. -/
def relations : Submodule (Pol K s) (Forms K s I) :=
  Submodule.span _ {a | ∃ η : Part s, blocks η = 2 ∧
    ∃ f : Forms K s I, f.comp (F.T ⊤ η le_top).mulVecLin = a}

def insert : (I → Pol K s) →ₗ[Pol K s] F.diagram.Vec 1 :=
  LinearMap.pi fun x => LinearMap.proj (ι := I) x.2

theorem read_insert (x : I → Pol K s) : F.readAt (root s) (F.insert x) = x := rfl

theorem insert_read (x : F.diagram.Vec 1) : F.insert (F.readAt (root s) x) = x := by
  funext ⟨l,i⟩
  rw [unique_root l]
  rfl

def pairCuts : Forms K s I →ₗ[K] Module.Dual K F.Total :=
  F.beforeCuts.comp ((F.readAt (root s)).dualMap.restrictScalars K)

theorem pairCuts_onto : Function.Surjective F.pairCuts := by
  intro f
  obtain ⟨a,ha⟩ := F.polynomial_resolution.dual_surjective f
  have he : (a.comp F.insert).comp (F.readAt (root s)) = a :=
    LinearMap.ext fun x => congrArg a (F.insert_read x)
  refine ⟨a.comp F.insert,?_⟩
  change F.beforeCuts ((a.comp F.insert).comp (F.readAt (root s))) = f
  rw [he]
  exact ha

theorem pairCuts_var (a : Forms K s I) (r : Pol K s) (v : F.Total) :
    F.pairCuts (r • a) v = F.pairCuts a (r • v) :=
  F.polynomial_resolution.pair_action (a.comp (F.readAt (root s))) r v

omit [IsDomain K] in
theorem at_pair (π : Part s) (h : π ≠ ⊤) (b : Forms K s I) :
    b.comp (F.T ⊤ π le_top).mulVecLin ∈ F.relations := by
  obtain ⟨η,hη,hp⟩ := coarser_cut h
  refine Submodule.subset_span ⟨η,hη,b.comp (F.T η π hp).mulVecLin,?_⟩
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,mulVecLin_apply,mulVec_mulVec,F.comp]

theorem transpose_mem (g : Covector (Pol K s) F.diagram.Vec 1) :
    (g.comp (F.diagram.boundary 1)).comp F.insert ∈ F.relations := by
  let term := fun l : Cell (Part s) 2 =>
    ((g.comp (F.writeAt l)).comp (F.readAt l)).comp ((F.diagram.boundary 1).comp F.insert)
  have he : (g.comp (F.diagram.boundary 1)).comp F.insert = ∑ l, term l := by
    apply LinearMap.ext
    intro x
    simp only [term,LinearMap.sum_apply,LinearMap.comp_apply,← map_sum,F.expand]
  rw [he]
  apply Submodule.sum_mem
  intro l _
  obtain ⟨π,hπ,rfl⟩ := pair_form l
  have et : term (pairCell π hπ) = (g.comp (F.writeAt (pairCell π hπ))).comp
      (F.T ⊤ π le_top).mulVecLin := by
    apply LinearMap.ext
    intro x
    simp only [term,LinearMap.comp_apply,F.restriction,F.read_insert,mulVecLin_apply]
  rw [et]
  exact F.at_pair π hπ _

theorem pairCuts_kernel (a : Forms K s I) : F.pairCuts a = 0 ↔ a ∈ F.relations := by
  change F.polynomial_resolution.dualMap (a.comp (F.readAt (root s))) = 0 ↔ _
  rw [F.polynomial_resolution.dual_kernel]
  constructor
  · rintro ⟨g,hg⟩
    have he := F.transpose_mem g
    change (g.comp (F.diagram.complex.d 1)).comp F.insert ∈ F.relations at he
    rw [hg] at he
    exact he
  · intro ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨π,hπ,b,rfl⟩ := ha
      have hn : π ≠ ⊤ := by
        rintro rfl
        rw [ChainWeight.one_block] at hπ
        contradiction
      refine ⟨b.comp (F.readAt (pairCell π hn)),LinearMap.ext fun v => ?_⟩
      exact congrArg b (F.restriction v π hn)
    | zero => exact ⟨0,rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨g,hg⟩ := hx
      obtain ⟨f,hf⟩ := hy
      exact ⟨g+f,congrArg₂ (· + ·) hg hf⟩
    | smul r x _ hx =>
      obtain ⟨g,hg⟩ := hx
      exact ⟨r • g,congrArg (r • ·) hg⟩

abbrev Presented := Forms K s I ⧸ F.relations

/-- The full dual quotient, with the transpose variable action. -/
def presentation : F.Presented ≃ₗ[K] Module.Dual K F.Total :=
  let h : F.relations.restrictScalars K = F.pairCuts.ker :=
    Submodule.ext fun a => (F.pairCuts_kernel a).symm
  (Submodule.quotEquivOfEq _ _ h).trans (F.pairCuts.quotKerEquivOfSurjective F.pairCuts_onto)

theorem presentation_mk (a : Forms K s I) :
    F.presentation (Submodule.Quotient.mk a) = F.pairCuts a := rfl

theorem presentation_action (x : F.Presented) (r : Pol K s) (v : F.Total) :
    F.presentation (r • x) v = F.presentation x (r • v) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact F.pairCuts_var a r v

end Restrictions.System

end Cumulants

end
end CommutingLifts
