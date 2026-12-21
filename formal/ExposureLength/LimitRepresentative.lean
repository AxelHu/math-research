import ExposureLength.LimitBound

/-! Every evaluation on the bounded forms has a representative
whose norm is controlled by the reference function. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

open ChainOptima.Positive

variable [FiniteDimensional ℝ E]

theorem small_representative (hr : ∀ x ∈ K, 0 ≤ R x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ y : E, ‖y‖ ≤ C * R x ∧
      ∀ f ∈ bounded K R, f y = f x := by
  obtain ⟨U,hu,hs⟩ := spanning_tests (bounded K R : Set (E →ₗ[ℝ] ℝ))
  have he (x : E) (hx : ∀ f ∈ U, f x = 0) : ∀ f ∈ bounded K R, f x = 0 :=
    hs (LinearMap.applyₗ x) hx
  have hw (i : U) := bound_iff.mp (hu i.property)
  choose c hc hw using hw
  let M := ∑ i, c i
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => hc i
  let ev : E →ₗ[ℝ] (U → ℝ) := LinearMap.pi fun i : U => i.val
  have hu' : ev.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective ev.rangeRestrict hu'
  obtain ⟨g',hg'⟩ := g.exists_extend
  let G := LinearMap.toContinuousLinearMap g'
  refine ⟨max 1 (‖G‖ * M),one_pos.trans_le (le_max_left _ _),?_⟩
  intro x hx
  let y := g (ev.rangeRestrict x)
  have hy : ev.rangeRestrict y = ev.rangeRestrict x := DFunLike.congr_fun hg _
  refine ⟨y,?_,?_⟩
  · have hb : ‖ev x‖ ≤ M * R x := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hm (hr _ hx))).mpr
      intro i
      change ‖i.val x‖ ≤ _
      rw [Real.norm_eq_abs]
      have hi : c i ≤ M := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
      exact (hw i _ hx).trans (mul_le_mul_of_nonneg_right hi (hr _ hx))
    have h0 : y = G (ev x) := (DFunLike.congr_fun hg' (ev.rangeRestrict x)).symm
    rw [h0]
    refine (G.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hr _ hx)
  intro f hf
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply he _ _ f hf
  intro z hz
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val hy) (⟨z,hz⟩ : U))

theorem annihilating_point (hu : h ∉ bounded K R) :
    ∃ y : E, h y = 1 ∧ ∀ f ∈ bounded K R, f y = 0 := by
  let B : Submodule ℝ (Module.Dual ℝ E) := bounded K R
  have he : h ∉ B.dualCoannihilator.dualAnnihilator := by
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact hu
  rw [Submodule.mem_dualAnnihilator] at he
  push Not at he
  obtain ⟨x,hx,hx'⟩ := he
  refine ⟨(h x)⁻¹ • x,?_,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx']
  intro f hf
  rw [map_smul,(Submodule.mem_dualCoannihilator _).mp hx f hf,smul_zero]

end TangentChains.LimitRank
