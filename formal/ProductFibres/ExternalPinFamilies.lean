import ProductFibres.ExternalPinBound
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! Instantiate the two parameter families from the manuscript: fixed
subspaces and hyperplanes with unit normals in a zero-dimensional set. -/
noncomputable section
namespace ProductFibres.ExternalPinFamilies
open Set Module MeasureTheory ExternalPinBound
open scoped RealInnerProductSpace Topology
variable {X V : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]
variable {I ι : Type*} [Countable I] [Finite ι] {k : ℕ}

def fixedLeafProjection (W : Submodule ℝ X) : X→L[ℝ] X :=
  let J := W.linearProjOfIsCompl _ (Submodule.exists_isCompl W).choose_spec
  W.subtype.toContinuousLinearMap.comp J.toContinuousLinearMap

theorem fixedLeafProjection_mem (W : Submodule ℝ X) (x : X) : fixedLeafProjection W x∈W :=
  (W.linearProjOfIsCompl _ (Submodule.exists_isCompl W).choose_spec x).2

theorem fixedLeafProjection_fix (W : Submodule ℝ X) (x : X) (hx : x∈W) :
    fixedLeafProjection W x=x := by
  exact congrArg Subtype.val
    (Submodule.linearProjOfIsCompl_apply_left (Submodule.exists_isCompl W).choose_spec (⟨x,hx⟩ : W))

def movingLeafProjection (θ : X) : X→L[ℝ] X :=
  ContinuousLinearMap.id ℝ X-(innerSL ℝ θ).smulRight θ

omit [FiniteDimensional ℝ X] in
theorem movingLeafProjection_apply (θ v : X) :
    movingLeafProjection θ v=v-⟪θ,v⟫ • θ := rfl

omit [FiniteDimensional ℝ X] in
theorem movingLeafProjection_contDiff (v : X) :
    ContDiff ℝ 1 (fun θ=>movingLeafProjection θ v) := by
  simp only [movingLeafProjection_apply]
  exact contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

omit [FiniteDimensional ℝ X] in
theorem movingLeafProjection_fix (θ v : X) (hv : v∈(innerSL ℝ θ).ker) :
    movingLeafProjection θ v=v := by
  have h : ⟪θ,v⟫=0 := hv
  simp [movingLeafProjection_apply,h]

omit [FiniteDimensional ℝ X] in
theorem movingLeafProjection_mem (θ v : X) (hθ : ‖θ‖=1) :
    movingLeafProjection θ v∈(innerSL ℝ θ).ker := by
  change ⟪θ,movingLeafProjection θ v⟫=0
  simp [movingLeafProjection_apply,inner_sub_right,real_inner_smul_right,hθ]

variable [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The actual fixed test planes cost zero parameter dimensions; the moving
plane's parameters are exactly the exceptional unit directions. -/
theorem dimH_pins_fixed_or_moving
    (G : X→V) (basis : Basis ι ℝ V) (W : I→Submodule ℝ X)
    (Z : Set X) (hZ : dimH Z=0)
    (A : Set X) (hA : Dense A) (hAc : A.Countable)
    (hNorm : ContDiffOn ℝ 2 (fun y : V=>‖y‖) {y | y≠0}) (pins : Set V)
    (hCover : ∀ c∈pins,
      (∃ i,FlatLeafCertificate G c (fixedLeafProjection (W i)) k) ∨
      (∃ θ∈Z,FlatLeafCertificate G c (movingLeafProjection θ) k)) :
    dimH pins≤((finrank ℝ V-k : ℕ) : ENNReal) := by
  let proj (j : I⊕Unit) (θ : X) : X→L[ℝ] X := j.elim (fun i=>fixedLeafProjection (W i))
    (fun _=>movingLeafProjection θ)
  let S (j : I⊕Unit) : Set X := j.elim (fun _=>{0}) (fun _=>Z)
  have hproj (j : I⊕Unit) (v : X) : ContDiff ℝ 1 (fun θ=>proj j θ v) := by
    cases j with
    | inl i =>
      change ContDiff ℝ 1 (fun _ : X=>fixedLeafProjection (W i) v)
      exact contDiff_const
    | inr i => exact movingLeafProjection_contDiff v
  have hS (j : I⊕Unit) : dimH (S j)=0 := by
    cases j with
    | inl i => exact dimH_singleton (0:X)
    | inr i => exact hZ
  refine dimH_pins_with_flat_leaf_certificates G basis proj hproj S hS A hA hAc hNorm pins ?_
  intro c hc
  rcases hCover c hc with ⟨i,hi⟩ | ⟨θ,hθ,hh⟩
  · exact ⟨Sum.inl i,0,mem_singleton _,hi⟩
  · exact ⟨Sum.inr (),θ,hθ,hh⟩

#print axioms movingLeafProjection_mem
#print axioms dimH_pins_fixed_or_moving
end ProductFibres.ExternalPinFamilies
