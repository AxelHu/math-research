import ProductFibres.ArmLaw
import ProductFibres.Frames
import Mathlib.Analysis.Normed.Operator.Banach

/-! Linear parts of independent prefixes. The number and lengths of the
letters may be different on every arm, with empty words allowed. -/
noncomputable section
namespace ProductFibres.Blocks
open Function

abbrev Frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] E)ˣ

def dilation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : 0 < r) : Frame E where
  val := r • ContinuousLinearMap.id ℝ E
  inv := r⁻¹ • ContinuousLinearMap.id ℝ E
  val_inv := by
    ext x
    exact smul_inv_smul₀ hr.ne' x
  inv_val := by
    ext x
    exact inv_smul_smul₀ hr.ne' x

variable {I : Type*} [Fintype I] {X : I → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

def block (A : ∀ i, X i ≃L[ℝ] X i) : Frame (∀ i, X i) :=
  (ContinuousLinearEquiv.piCongrRight A).toUnit

@[simp] theorem block_apply (A : ∀ i, X i ≃L[ℝ] X i) (x : ∀ i, X i) (j : I) :
    (block A).val x j = A j (x j) := rfl

variable [DecidableEq I]

def arm (i : I) (A : X i ≃L[ℝ] X i) : Frame (∀ j, X j) :=
  block (update (fun j => ContinuousLinearEquiv.refl ℝ (X j)) i A)

@[simp] theorem arm_self (i : I) (A : X i ≃L[ℝ] X i) (x : ∀ j, X j) :
    (arm i A).val x i = A (x i) := by simp [arm]

theorem arm_other (i : I) (A : X i ≃L[ℝ] X i) (x : ∀ j, X j) {j : I} (h : j ≠ i) :
    (arm i A).val x j = x j := by simp [arm,h]

theorem affine (i : I) (A : X i ≃L[ℝ] X i) (b : X i) (x : ∀ j, X j) :
    Arm.act i (fun z => b + A z) x = Pi.single i b + (arm i A).val x := by
  ext j
  by_cases h : j = i
  · subst j
    simp [Arm.act]
  · simp [Arm.act,h,arm_other i A x h]

variable {J : I → Type*} (A : ∀ i, J i → X i ≃L[ℝ] X i)

def letters : Set (Frame (∀ j, X j)) :=
  {g | (∃ i a, g = arm i (A i a)) ∨ (∃ r h, g = dilation _ r h)}

def word (i : I) : List (J i) → X i ≃L[ℝ] X i
  | [] => ContinuousLinearEquiv.refl ℝ (X i)
  | a :: w => (word i w).trans (A i a)

theorem single_word (i : I) (w : List (J i)) :
    arm i (word A i w) ∈ Subgroup.closure (letters A) := by
  induction w with
  | nil =>
    have he : arm i (word A i []) = 1 := by
      apply Units.ext
      ext x j
      by_cases h : j = i
      · subst j
        rw [arm_self]
        rfl
      · exact arm_other _ _ _ h
    rw [he]
    exact Subgroup.one_mem _
  | cons a w ih =>
    have he : arm i (word A i (a::w)) = arm i (A i a) * arm i (word A i w) := by
      apply Units.ext
      ext x j
      rw [Units.val_mul,ContinuousLinearMap.mul_apply]
      by_cases h : j = i
      · subst j
        simp [word]
      · rw [arm_other _ _ _ h,arm_other _ _ _ h,arm_other _ _ _ h]
    rw [he]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨i,a,rfl⟩)) ih

def prefixes : Set (Frame (∀ j, X j)) :=
  {g | (∃ w : ∀ i, List (J i), g = block fun i => word A i (w i)) ∨
    (∃ r h, g = dilation _ r h)}

theorem group_le : Subgroup.closure (prefixes A) ≤ Subgroup.closure (letters A) := by
  apply (Subgroup.closure_le _).mpr
  rintro g (⟨w,rfl⟩ | hd)
  · let B (s : Finset I) := block fun i =>
      if i ∈ s then word A i (w i) else ContinuousLinearEquiv.refl ℝ (X i)
    have h : ∀ s : Finset I, B s ∈ Subgroup.closure (letters A) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have he : B ∅ = 1 := by
          apply Units.ext
          ext x j
          simp [B]
        rw [he]
        exact Subgroup.one_mem _
      | @insert i s hi ih =>
        have he : B (insert i s) = arm i (word A i (w i)) * B s := by
          apply Units.ext
          ext x j
          rw [Units.val_mul,ContinuousLinearMap.mul_apply]
          by_cases he : j = i
          · subst j
            simp [B,hi]
          · rw [arm_other _ _ _ he]
            simp [B,he]
        rw [he]
        exact Subgroup.mul_mem _ (single_word A i _) ih
    simpa [B] using h Finset.univ
  · exact Subgroup.subset_closure (Or.inr hd)

end ProductFibres.Blocks
