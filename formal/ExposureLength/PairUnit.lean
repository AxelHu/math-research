import ExposureLength.PairNoDrift

/-! Unit positive normals form a compact set. A spanning cone
has one direction on which all those normals are strictly positive. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


def units (K : Set E) :=
  Metric.sphere (0 : E →L[ℝ] ℝ) 1 ∩ {w | ∀ x ∈ K, 0 ≤ w x}

variable [FiniteDimensional ℝ E]

theorem compact_units (K : Set E) : IsCompact (units K) := by
  apply (isCompact_sphere _ _).inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ x).continuous

theorem unit_separate (hk : ConeHyp K) (hx : x ∉ K) :
    ∃ w ∈ units K, w x < 0 := by
  obtain ⟨f,hf,hn⟩ := hk.separate hx
  let g := LinearMap.toContinuousLinearMap f
  have hg : g ≠ 0 := by
    intro h
    have h0 : g x = 0 := DFunLike.congr_fun h x
    exact hn.ne h0
  have hpos := inv_pos.mpr (norm_pos_iff.mpr hg)
  refine ⟨‖g‖⁻¹ • g,⟨?_,fun y hy => mul_nonneg hpos.le (hf _ hy)⟩,
    mul_neg_of_pos_of_neg hpos hn⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

theorem strict_direction (hspan : Submodule.span ℝ K = ⊤) :
    ∃ e : E, ∀ w ∈ units K, 0 < w e := by
  obtain ⟨F,hF,hs⟩ := ChainOptima.Positive.spanning_tests K
  refine ⟨∑ x ∈ F, x,?_⟩
  intro w hw
  rw [map_sum]
  have hp (x) (hx : x ∈ F) := hw.2 x (hF hx)
  refine (Finset.sum_nonneg hp).lt_of_ne fun he => ?_
  have hv (x) (hx : x ∈ F) : w x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hp).mp he.symm x hx
  have hle : Submodule.span ℝ K ≤ LinearMap.ker w.toLinearMap :=
    Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (hs w.toLinearMap hv x hx)
  rw [hspan] at hle
  have hn : w = 0 := ContinuousLinearMap.ext fun x =>
    LinearMap.mem_ker.mp (hle (show x ∈ (⊤ : Submodule ℝ E) from trivial))
  have ho := hw.1
  simp [hn] at ho

end TangentChains.Pair
