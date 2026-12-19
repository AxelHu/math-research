import MultiplicativeConvolutions.CommonLpBandLimit
import MultiplicativeConvolutions.DyadicRealTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Identify the jointly constructed L¹ and Lᵖ limit with the actual Radon--Nikodym derivative by compactly supported smooth tests. -/
noncomputable section
namespace MultiplicativeConvolutions.LpDensityIdentification
open Set Filter MeasureTheory Topology Complex
open MultiplicativeConvolutions.DyadicAbsoluteContinuity
open MultiplicativeConvolutions.CommonLpBandLimit
open MultiplicativeConvolutions.DyadicRealTests
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem identify (μ : Measure V) [IsFiniteMeasure μ] (hac : μ≪volume)
    {p : ℝ≥0∞} (hp : 1≤p)
    (hf' : ∀ n,MemLp (fun x=>(dyadicSmooth μ n x).re) p volume)
    (h₁ : Summable fun n=>∫ x, ‖(dyadicSmooth μ (n+1) x).re-(dyadicSmooth μ n x).re‖)
    (hp' : Summable fun n=>(eLpNorm ((fun x=>(dyadicSmooth μ (n+1) x).re)-(fun x=>(dyadicSmooth μ n x).re)) p volume).toReal) :
    MemLp (fun x=>(μ.rnDeriv volume x).toReal) p volume := by
  let f (n : ℕ) (x : V) := (dyadicSmooth μ n x).re
  have hf (n : ℕ) : Integrable (f n):=(dyadicSmooth_integrable μ n).re
  obtain ⟨g,hg,ht⟩:=compatible_limit hp f hf hf' h₁ hp'
  have hr : Integrable (fun x=>(μ.rnDeriv volume x).toReal) := by
    simpa using (Measure.integrableOn_toReal_rnDeriv (ν:=volume) (measure_ne_top μ univ))
  refine hg.ae_eq (ae_eq_of_integral_contDiff_smul_eq (L1.integrable_coeFn g).locallyIntegrable hr.locallyIntegrable ?_)
  intro w hw hcompact
  obtain ⟨B,hB⟩ := hcompact.exists_bound_of_continuous hw.continuous
  have H:=tendsto_nhds_unique (test_limit f hf ht hw.continuous.aestronglyMeasurable hB)
    (bounded_real_test μ w hw.continuous hB)
  change (∫ x,w x * g x) = ∫ x,w x*(μ.rnDeriv volume x).toReal
  rw [H,←integral_toReal_rnDeriv_mul (f:=w) hac]
  exact integral_congr_ae (Eventually.of_forall (fun _=>mul_comm _ _))
end MultiplicativeConvolutions.LpDensityIdentification
