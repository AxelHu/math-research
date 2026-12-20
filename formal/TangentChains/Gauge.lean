import TangentChains.Perturbation

/-! A finite positive gauge for a family of nonnegative linear forms.
The estimate is valid even if their common kernel is nontrivial. -/

noncomputable section
namespace TangentChains

open ChainOptima.Positive
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {N : Set (E →ₗ[ℝ] ℝ)} {R : E → ℝ}

theorem finite_gauge (hn : ∀ f ∈ N, ∀ x ∈ K, 0 ≤ f x) :
    ∃ (U : Finset (E →ₗ[ℝ] ℝ)) (h : E →ₗ[ℝ] ℝ), (U : Set _) ⊆ N ∧
      (∀ x, (∀ f ∈ U, f x = 0) → ∀ f ∈ N, f x = 0) ∧
      (∀ x, (∀ f ∈ N, f x = 0) → h x = 0) ∧
      ∀ p ∈ K, ∃ q, ‖q‖ ≤ h p ∧ ∀ f ∈ N, f q = f p := by
  obtain ⟨U,hu,hs⟩ := spanning_tests N
  have he (x : E) (hx : ∀ f ∈ U, f x = 0) : ∀ f ∈ N, f x = 0 :=
    hs (LinearMap.applyₗ x) hx
  let ev : E →ₗ[ℝ] (U → ℝ) := LinearMap.pi fun i : U => i.val
  have hu' : ev.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective ev.rangeRestrict hu'
  obtain ⟨g',hg'⟩ := g.exists_extend
  let G := LinearMap.toContinuousLinearMap g'
  let h : E →ₗ[ℝ] ℝ := ‖G‖ • ∑ f ∈ U, f
  refine ⟨U,h,hu,he,?_,?_⟩
  · intro x hx
    unfold h
    rw [LinearMap.smul_apply,LinearMap.sum_apply]
    rw [Finset.sum_eq_zero (fun f hf => hx f (hu hf)),smul_zero]
  intro p hp
  let q := g (ev.rangeRestrict p)
  have hq : ev.rangeRestrict q = ev.rangeRestrict p := DFunLike.congr_fun hg _
  refine ⟨q,?_,?_⟩
  · have hm : ‖ev p‖ ≤ ∑ f ∈ U, f p := by
      have hb (f) (hf : f ∈ U) := hn f (hu hf) p hp
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hb)).mpr
      intro i
      change ‖i.val p‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (hb i.val i.property)]
      exact Finset.single_le_sum hb i.property
    unfold h
    rw [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
    have heq : q = G (ev p) := (DFunLike.congr_fun hg' (ev.rangeRestrict p)).symm
    rw [heq]
    exact (G.le_opNorm (ev p)).trans
      (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  intro f hf
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply he _ _ f hf
  intro z hz
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val hq) (⟨z,hz⟩ : U))

theorem face_gauge (K : Set E) (R : E → ℝ) :
    ∃ h ∈ DualFace K R, ∀ f ∈ Submodule.span ℝ (DualFace K R), ∀ p ∈ K,
      |f p| ≤ ‖LinearMap.toContinuousLinearMap f‖ * h p := by
  obtain ⟨_,h,_,_,hz,he⟩ := finite_gauge (N := DualFace K R) (K := K)
    (fun _ hf p hp => (hf p hp).1)
  refine ⟨h,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,_⟩ := he p hp
    exact ⟨(norm_nonneg q).trans hq,fun h => hz p (fun _ hf => (hf p hp).2 h)⟩
  intro f hf p hp
  obtain ⟨q,hq,heq⟩ := he p hp
  have hi : f q = f p := by
    induction hf using Submodule.span_induction with
    | mem x hx => exact heq x hx
    | zero => rfl
    | add x y _ _ ix iy => rw [LinearMap.add_apply,LinearMap.add_apply,ix,iy]
    | smul a x _ ih => rw [LinearMap.smul_apply,LinearMap.smul_apply,ih]
  rw [← hi,← Real.norm_eq_abs]
  exact ((LinearMap.toContinuousLinearMap f).le_opNorm q).trans
    (mul_le_mul_of_nonneg_left hq (norm_nonneg _))

end TangentChains
