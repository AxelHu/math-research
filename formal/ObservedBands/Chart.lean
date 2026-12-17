import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Direction charts on either open hemisphere, with the pin at the origin.
We work with a general linear coordinate system (b,L). -/

namespace ObservedBands

open Filter Topology
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def chart (b : E →L[ℝ] ℝ) (L : E →L[ℝ] F) (x : E) : F :=
  (b x)⁻¹ • L x

variable (b : E →L[ℝ] ℝ) (L : E →L[ℝ] F)

theorem chart_deriv {x : E} (hx : b x ≠ 0) (v : E) :
    b x • fderiv ℝ (chart b L) x v + b v • chart b L x = L v := by
  have hd : DifferentiableAt ℝ (chart b L) x :=
    ((b.differentiableAt).inv hx).smul L.differentiableAt
  have he : (⇑b • chart b L) =ᶠ[𝓝 x] L := by
    filter_upwards [b.continuous.continuousAt.eventually_ne hx] with y hy
    change b y • (b y)⁻¹ • L y = L y
    exact smul_inv_smul₀ hy _
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_smul b.differentiableAt hd,b.fderiv,L.fderiv] at h
  exact DFunLike.congr_fun h v

theorem radial_kernel (inj : ∀ u v, b u = b v → L u = L v → u = v)
    {x : E} (hx : b x ≠ 0) (v : E) :
    fderiv ℝ (chart b L) x v = 0 ↔ ∃ c : ℝ, v = c • x := by
  have h := chart_deriv b L hx v
  constructor
  · intro hv
    rw [hv,smul_zero,zero_add] at h
    refine ⟨b v / b x, inj _ _ ?_ ?_⟩
    · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
    · rw [map_smul,div_eq_mul_inv,mul_smul]
      exact h.symm
  · rintro ⟨c,rfl⟩
    have hc : b (c • x) • chart b L x = L (c • x) := by
      rw [map_smul,smul_eq_mul,chart,mul_smul,smul_inv_smul₀ hx,map_smul]
    rw [hc] at h
    exact (smul_eq_zero.mp (add_right_cancel (h.trans (zero_add _).symm))).resolve_left hx

theorem chart_surjective (sur : ∀ w, ∃ v, b v = 0 ∧ L v = w)
    {x : E} (hx : b x ≠ 0) :
    Function.Surjective (fderiv ℝ (chart b L) x) := by
  intro w
  obtain ⟨v,hv,hL⟩ := sur (b x • w)
  have h := chart_deriv b L hx v
  rw [hv,zero_smul,add_zero,hL] at h
  have hh := congrArg (fun y : F => (b x)⁻¹ • y) h
  exact ⟨v,by simpa only [inv_smul_smul₀ hx] using hh⟩

/-- A proper subspace avoiding the radial vector has no rank loss. -/
theorem no_loss (inj : ∀ u v, b u = b v → L u = L v → u = v)
    {x : E} (hx : b x ≠ 0) (V : Submodule ℝ E) (hv : x ∉ V) :
    Set.InjOn (fderiv ℝ (chart b L) x) V := by
  intro u hu v hw he
  have h : fderiv ℝ (chart b L) x (u-v) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨c,hc⟩ := (radial_kernel b L inj hx _).mp h
  by_cases hc0 : c = 0
  · rw [hc0,zero_smul] at hc
    exact sub_eq_zero.mp hc
  have hm := V.sub_mem hu hw
  rw [hc] at hm
  exact (hv ((V.smul_mem_iff hc0).mp hm)).elim

end ObservedBands
