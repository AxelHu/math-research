import ProductFibres.Expansions

/-! A stopped overshoot in each coordinate puts both the normalized
map and its inverse in fixed operator-norm balls. -/
noncomputable section
namespace ProductFibres.Stop
open MeasureTheory Set Function Blocks Splice
open scoped ENNReal

variable {I : Type*} [Fintype I] {X : I → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  {J : I → Type*} (A : ∀ i, J i → X i ≃L[ℝ] X i)

def subgroup : Subgroup (Frame (∀ i, X i)) := Subgroup.closure (prefixes A)

theorem letter_in [DecidableEq I] (i : I) (a : J i) : arm i (A i a) ∈ subgroup A := by
  refine Subgroup.subset_closure (Or.inl ⟨update (fun j => ([] : List (J j))) i [a],?_⟩)
  apply Units.ext
  ext x j
  by_cases h : j = i
  · subst j
    simp [word]
  · simp [word,h,arm_other i (A i a) x h]

def scales (g : Frame (∀ i, X i)) (r : I → ℝ) : Prop :=
  ∀ (x : ∀ i, X i) (j : I), ‖g.val x j‖ = r j * ‖x j‖

theorem norm_limits {g : Frame (∀ i, X i)} {d : ℝ} (hd : 0 < d)
    (h : ∀ x i, d*‖x i‖ ≤ ‖g.val x i‖ ∧ ‖g.val x i‖ ≤ ‖x i‖) :
    ‖g.val‖ ≤ 1 ∧ ‖(g⁻¹).val‖ ≤ d⁻¹ := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (h x i).2.trans (norm_le_pi_norm x i)
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hd).le
    intro x
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [le_inv_mul_iff₀ hd]
    refine (h ((g⁻¹).val x) i).1.trans ?_
    rw [← ContinuousLinearMap.mul_apply,Units.mul_inv,ContinuousLinearMap.one_apply]
    exact norm_le_pi_norm _ _

variable [∀ i, MeasurableSpace (X i)]

theorem terminal (μ : Measure (∀ i, X i)) {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (z : ∀ i, X i) {g : Frame (∀ i, X i)} (hg : g ∈ subgroup A)
    {r : I → ℝ} (hr : scales g r) (h₁ : ∀ i, t*d ≤ r i) (h₂ : ∀ i, r i ≤ t) :
    expands (μ.map (fun x => z + g.val x))
      (fresh μ (subgroup A) (max 1 d⁻¹) t) := by
  let C := (dilation _ t ht)⁻¹ * g
  have he (x : ∀ i, X i) : C.val x = t⁻¹ • g.val x := rfl
  have hC : C ∈ bounded (subgroup A : Set _) (max 1 d⁻¹) := by
    have hnorm : ∀ x i, d*‖x i‖ ≤ ‖C.val x i‖ ∧ ‖C.val x i‖ ≤ ‖x i‖ := by
      intro x i
      rw [he,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,hr]
      constructor
      · rw [le_inv_mul_iff₀ ht,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h₁ i) (norm_nonneg _)
      · rw [inv_mul_le_iff₀ ht]
        exact mul_le_mul_of_nonneg_right (h₂ i) (norm_nonneg _)
    obtain ⟨hu,hv⟩ := norm_limits hd hnorm
    refine ⟨⟨hu.trans (le_max_left ..),hv.trans (le_max_right ..)⟩,subset_closure ?_⟩
    exact (subgroup A).mul_mem ((subgroup A).inv_mem
      (Subgroup.subset_closure (Or.inr ⟨t,ht,rfl⟩))) hg
  have hi : μ.map (fun x => z + g.val x) =
      fresh μ (subgroup A) (max 1 d⁻¹) t (z,⟨C,hC⟩) := by
    unfold fresh
    refine congrArg (fun f => μ.map f) ?_
    exact funext fun x => by simp only [he,smul_inv_smul₀ ht.ne']
  rw [hi]
  exact atomic _ _

end ProductFibres.Stop
