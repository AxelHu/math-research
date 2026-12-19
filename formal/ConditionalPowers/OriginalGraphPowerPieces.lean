import ConditionalPowers.OriginalGraphVerticalBall
import ConditionalPowers.RestrictionSlope
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric ProbabilityTheory Set Filter Real
open scoped ENNReal ProbabilityTheory Topology
namespace ConditionalPowers.OriginalGraphPowerPieces
open FibreMeasure
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
omit [SecondCountableTopology X] [BorelSpace X] in
/-- Convert pointwise exact dimension into an eventual small-ball bound; zero-mass balls do not require taking their logarithm. -/
theorem power (μ:Measure X) [IsFiniteMeasure μ] {x:X} {d α:ℝ} (hd:Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 d)) (lt:α<d):
    ∀ᶠ r:ℝ in 𝓝[>] 0,μ (ball x r)≤ENNReal.ofReal (r^α):=by
  have pos:∀ᶠ r:ℝ in 𝓝[>] 0,0<r:=self_mem_nhdsWithin
  have small:∀ᶠ r:ℝ in 𝓝[>] 0,r<1:=(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hd.eventually_const_lt lt,pos,small] with r hh hr h1
  by_cases hz:μ (ball x r)=0
  · simp [hz]
  have p:0<μ.real (ball x r):=ENNReal.toReal_pos hz (measure_ne_top _ _)
  change α<log (μ.real (ball x r))/log r at hh
  have l:μ.real (ball x r)≤r^α:=by
    apply (log_le_log_iff p (rpow_pos_of_pos hr _)).mp
    rw [log_rpow hr];exact (lt_div_iff_of_neg (log_neg hr h1)).mp hh |>.le
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal l
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Turn almost-sure vertical exact dimension into countably many measurable pieces. True uniform caps on each piece follow for *all* real radii by a single rational enlargement, and apply at each contributing vertical point. -/
theorem pieces (μ:Measure X) [IsFiniteMeasure μ] (K:Kernel X Y) [IsMarkovKernel K] {b α:ℝ} (pos:0≤α) (lt:α<b)
    (ed:∀ᵐ x ∂μ,exactLocal (K x) b):
    ∃ S:ℕ→Set (X×Y),(∀ n,MeasurableSet (S n)) ∧ (∀ᵐ z ∂μ ⊗ₘ K,∃ n,z∈S n) ∧
      ∀ n:ℕ,∀ r:ℝ,0<r → 3*r<1/((n:ℝ)+1) → ∀ w∈S n,K w.1 (ball w.2 (2*r))≤ENNReal.ofReal ((3*r)^α):=by
  classical
  let S:=fun n:ℕ=>{w:X×Y | ∀ q:ℚ,0<(q:ℝ) → (q:ℝ)<1/((n:ℝ)+1) → K w.1 (ball w.2 q)≤ENNReal.ofReal ((q:ℝ)^α)}
  have ms (n:ℕ):MeasurableSet (S n):=by
    simp only [S,setOf_forall]
    refine MeasurableSet.iInter fun q=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun _=>?_
    let D: Set ((X×Y)×Y):={z|dist z.2 z.1.2<(q:ℝ)}
    have mD:MeasurableSet D:=measurableSet_lt (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
    let η:=Kernel.prodMkRight Y K
    have m:Measurable (fun w:X×Y=>K w.1 (ball w.2 q)):=Kernel.measurable_kernel_prodMk_left (κ:=η) mD
    exact measurableSet_le m measurable_const
  refine ⟨S,ms,?_,?_⟩
  · apply Measure.ae_compProd_of_ae_ae (by simp only [setOf_exists];exact MeasurableSet.iUnion ms)
    filter_upwards [ed] with x hx
    filter_upwards [hx] with y hy
    obtain ⟨u,hu,sub⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (power (K x) hy lt)
    obtain ⟨n,hn⟩:=exists_nat_one_div_lt (show 0<u from hu)
    exact ⟨n,fun q hq hr=>sub ⟨hq,hr.trans hn⟩⟩
  · intro n r hr small w hw
    obtain ⟨q,l,u⟩:=exists_rat_btwn (by linarith:2*r<3*r)
    have posq:0<(q:ℝ):=(by linarith:0<2*r).trans l
    exact ((measure_mono (ball_subset_ball l.le)).trans (hw q posq (u.trans small))).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow posq.le u.le pos))
#print axioms pieces
end ConditionalPowers.OriginalGraphPowerPieces
