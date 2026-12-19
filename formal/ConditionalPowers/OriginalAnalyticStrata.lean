import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology Metric
namespace ConditionalPowers.OriginalAnalyticStrata
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem flat {f:X→ℝ} {x:X} (an:AnalyticAt ℝ f x) (jets:∀ n:ℕ,iteratedFDeriv ℝ n f x=0):f=ᶠ[𝓝 x] 0:=by
  obtain ⟨P,r,pow⟩:=an
  have small:∀ᶠ y in 𝓝 x, y-x∈eball 0 r:=by
    have lim:Tendsto (fun y:X=>y-x) (𝓝 x) (𝓝 0):=by simpa using ((continuous_id.sub (continuous_const (y:=x))).tendsto x)
    exact lim (eball_mem_nhds _ pow.r_pos)
  filter_upwards [small] with y hy
  have hs:=pow.hasSum_iteratedFDeriv hy
  simpa [jets] using hs.tsum_eq.symm
/-- The whole zero set is covered by the countably many regular zero sets of the vector-valued derivative tensors. One need not take an uncountable union over directional derivative tests. -/
theorem cover {U:Set X} {f:X→ℝ} (conn:IsPreconnected U) (an:AnalyticOnNhd ℝ f U) (nontriv:∃ z∈U,f z≠0) :
    {x∈U|f x=0}⊆⋃ n:ℕ,{x∈U|iteratedFDeriv ℝ n f x=0 ∧ fderiv ℝ (iteratedFDeriv ℝ n f) x≠0}:=by
  classical
  intro x hx
  have ex:∃ n:ℕ,iteratedFDeriv ℝ n f x≠0:=by
    by_contra! al
    obtain ⟨z,hz,hit⟩:=nontriv
    exact hit (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero conn hx.1 (flat (an _ hx.1) al) hz)
  let l:=Nat.find ex
  have nz:iteratedFDeriv ℝ l f x≠0:=Nat.find_spec ex
  have init:iteratedFDeriv ℝ 0 f x=0:=by ext v; simp [iteratedFDeriv_zero_eq_comp,Function.comp_apply,hx.2]
  have ne:l≠0:=by intro eq;apply nz;rw [eq];exact init
  obtain ⟨n,eq⟩:=Nat.exists_eq_succ_of_ne_zero ne
  refine mem_iUnion.mpr ⟨n,hx.1,not_not.mp (Nat.find_min ex (show n<l by omega)),?_⟩
  intro bad;apply nz;rw [eq,iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,bad];rfl
#print axioms cover
end ConditionalPowers.OriginalAnalyticStrata
