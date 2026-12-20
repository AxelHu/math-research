import ChainOptima.Positive.Spanning
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The dual face of a nonnegative finite maximum and stability of
its zero set under small admissible perturbations. -/

noncomputable section
namespace TangentChains

open ChainOptima.Positive Filter Topology
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ}

def DualFace (K : Set E) (R : E → ℝ) : Set (E →ₗ[ℝ] ℝ) :=
  {f | ∀ p ∈ K, 0 ≤ f p ∧ (R p = 0 → f p = 0)}

def MaximumOn (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ) : Prop :=
  ∀ p ∈ K, (∀ i, F i p ≤ R p) ∧ ∃ i, F i p = R p

theorem face_span_zero {f : E →ₗ[ℝ] ℝ} (hf : f ∈ Submodule.span ℝ (DualFace K R))
    {p : E} (hp : p ∈ K) (hz : R p = 0) : f p = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact (hx _ hp).2 hz
  | zero => rfl
  | add x y _ _ ix iy => rw [LinearMap.add_apply,ix,iy,add_zero]
  | smul a x _ ih => rw [LinearMap.smul_apply,ih,smul_zero]

variable [FiniteDimensional ℝ E]

def Stable (K : Set E) (R : E → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ f ∈ Submodule.span ℝ (DualFace K R),
    ‖LinearMap.toContinuousLinearMap f‖ < ε → (∀ p ∈ K, 0 ≤ R p + f p) →
      ∀ p ∈ K, (R p + f p = 0 ↔ R p = 0)

def StableFor (K : Set E) (ι : Type*) : Prop :=
  ∀ (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ), MaximumOn K F R → (∀ p ∈ K, 0 ≤ R p) → Stable K R

theorem norm_of_pointwise (hk : Submodule.span ℝ K = ⊤) {f : ℕ → E →ₗ[ℝ] ℝ}
    (ht : ∀ p ∈ K, Tendsto (fun j => f j p) atTop (𝓝 0)) :
    Tendsto (fun j => LinearMap.toContinuousLinearMap (f j)) atTop (𝓝 0) := by
  obtain ⟨U,hu,h⟩ := spanning_tests K
  let ev : (E →L[ℝ] ℝ) →ₗ[ℝ] (U → ℝ) :=
    LinearMap.pi fun p : U => (ContinuousLinearMap.apply ℝ ℝ p.val).toLinearMap
  have he : ev.ker = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have hz := LinearMap.mem_ker.mp hg
    have hz' := h g.toLinearMap fun p hp => congrFun hz (⟨p,hp⟩ : U)
    have hh : Submodule.span ℝ K ≤ g.toLinearMap.ker :=
      Submodule.span_le.mpr fun p hp => LinearMap.mem_ker.mpr (hz' p hp)
    rw [hk] at hh
    change g = 0
    ext p
    exact LinearMap.mem_ker.mp (hh (show p ∈ (⊤ : Submodule ℝ E) from trivial))
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective ev he
  have hv : Tendsto (fun j => ev (LinearMap.toContinuousLinearMap (f j))) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun p => ht p.val (hu p.property)
  have hs := (g.continuous_of_finiteDimensional.tendsto _).comp hv
  rw [map_zero] at hs
  have hi (z : E →L[ℝ] ℝ) : g (ev z) = z := DFunLike.congr_fun hg z
  simpa only [Function.comp_def,hi] using hs

theorem Stable.eventual (h : Stable K R) (hk : Submodule.span ℝ K = ⊤)
    {f : ℕ → E →ₗ[ℝ] ℝ} (ht : ∀ p ∈ K, Tendsto (fun j => f j p) atTop (𝓝 0))
    (hf : ∀ᶠ j in atTop, f j ∈ Submodule.span ℝ (DualFace K R))
    (hn : ∀ j, ∀ p ∈ K, 0 ≤ R p + f j p) :
    ∀ᶠ j in atTop, ∀ p ∈ K, (R p + f j p = 0 ↔ R p = 0) := by
  obtain ⟨ε,he,hε⟩ := h
  have hh := Metric.tendsto_nhds.mp (norm_of_pointwise hk ht) ε he
  filter_upwards [hf,hh] with j hj hj'
  rw [dist_zero_right] at hj'
  exact hε _ hj hj' (hn j)

end TangentChains
