import MovingExceptions.Fractions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

/-! The actual function ring on a connected open domain, with
functions identified by their values on that domain. -/
namespace MovingExceptions

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E)

def analyticRing : Subalgebra ℝ (U → ℝ) where
  carrier := {f | ∃ g : E → ℝ, AnalyticOnNhd ℝ g U ∧ ∀ x : U, g x = f x}
  algebraMap_mem' r := ⟨fun _ => r,analyticOnNhd_const,fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,h₁⟩ ⟨g,hg,h₂⟩
    exact ⟨f + g,hf.add hg,fun x => congrArg₂ (· + ·) (h₁ x) (h₂ x)⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,h₁⟩ ⟨g,hg,h₂⟩
    exact ⟨fun x => f x * g x,hf.mul hg,fun x => congrArg₂ (· * ·) (h₁ x) (h₂ x)⟩

theorem separates_analytic (f : analyticRing U) (hf : f ≠ 0) :
    ∃ e : analyticRing U →ₐ[ℝ] ℝ, e f ≠ 0 := by
  by_contra! h
  apply hf
  apply Subtype.ext
  funext x
  exact h ((Pi.evalAlgHom ℝ (fun _ : U => ℝ) x).comp (analyticRing U).val)

theorem analytic_domain (ho : IsOpen U) (hc : IsConnected U) :
    IsDomain (analyticRing U) := by
  haveI : Nonempty U := hc.nonempty.to_subtype
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro f g hfg
  apply or_iff_not_imp_left.mpr
  intro hf
  obtain ⟨F,hF,eF⟩ := f.property
  obtain ⟨G,hG,eG⟩ := g.property
  have hx : ∃ x : U, F x ≠ 0 := by
    by_contra! h
    exact hf (Subtype.ext (funext fun x => (eF x).symm.trans (h x)))
  obtain ⟨x,hx⟩ := hx
  have hlocal : G =ᶠ[𝓝 (x : E)] fun _ => 0 := by
    filter_upwards [ho.mem_nhds x.property,(hF x x.property).continuousAt.eventually_ne hx]
      with y hy hfy
    apply (mul_eq_zero.mp _).resolve_left hfy
    rw [eF ⟨y,hy⟩,eG ⟨y,hy⟩]
    exact congrArg (fun a : analyticRing U => a.val ⟨y,hy⟩) hfg
  have h := hG.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hc.isPreconnected x.property hlocal
  exact Subtype.ext (funext fun y => (eG y).symm.trans (h y.property))

theorem analytic_constants (ho : IsOpen U) (hc : IsConnected U)
    {K : Type*} [Field K] [Algebra ℝ K] [Algebra (analyticRing U) K]
    [IsFractionRing (analyticRing U) K] [IsScalarTower ℝ (analyticRing U) K]
    (a : K) (ha : IsIntegral ℝ a) : ∃ b : ℝ, algebraMap ℝ K b = a := by
  haveI := analytic_domain U ho hc
  exact fraction_constants (analyticRing U) (separates_analytic U) a ha

end MovingExceptions
