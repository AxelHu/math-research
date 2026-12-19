import ConditionalPowers.OriginalGraphPowerPieces
import ConditionalPowers.RestrictionSlope
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric ProbabilityTheory Set Filter Real
open scoped ENNReal ProbabilityTheory Topology
namespace ConditionalPowers.OriginalGraphRationalProfile
open FibreMeasure
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
omit [BorelSpace Y] [SecondCountableTopology Y] in
def Good (μ:Measure Y) (y:Y) (α:ℝ):Prop:=∃ n:ℕ,∀ q:ℚ,0<(q:ℝ) → (q:ℝ)<1/((n:ℝ)+1) → μ (ball y q)≤ENNReal.ofReal ((q:ℝ)^α)
omit [BorelSpace Y] [SecondCountableTopology Y] in
theorem of_exact (m:Measure Y) [IsFiniteMeasure m] {b α:ℝ} (lt:α<b) (ed:exactLocal m b):∀ᵐ y ∂m,Good m y α:=by
  filter_upwards [ed] with y hy
  obtain ⟨u,hu,sub⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (OriginalGraphPowerPieces.power m hy lt)
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt (show 0<u from hu)
  exact ⟨n,fun q hq hr=>sub ⟨hq,hr.trans hn⟩⟩
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem goodSet (K:Kernel X Y) [IsMarkovKernel K] (α:ℝ):MeasurableSet {z:X×Y | Good (K z.1) z.2 α}:=by
  simp only [Good,setOf_exists,setOf_forall]
  refine MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun q=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun _=>?_
  let D:Set ((X×Y)×Y):={z|dist z.2 z.1.2<(q:ℝ)}
  have mD:MeasurableSet D:=measurableSet_lt (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
  let η:=Kernel.prodMkRight Y K
  have m:Measurable (fun w:X×Y=>K w.1 (ball w.2 q)):=Kernel.measurable_kernel_prodMk_left (κ:=η) mD
  exact measurableSet_le m measurable_const
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem lawSet (K:Kernel X Y) [IsMarkovKernel K] (α:ℝ):MeasurableSet {x | ∀ᵐ y ∂K x,Good (K x) y α}:=by
  let S:={z:X×Y | Good (K z.1) z.2 α}
  have m:Measurable (fun x=>K x (Prod.mk x ⁻¹' Sᶜ)):=Kernel.measurable_kernel_prodMk_left (goodSet K α).compl
  convert measurableSet_eq_fun m (measurable_const (a:=(0:ℝ≥0∞))) using 1
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Turn almost-sure vertical exact dimension into countably many measurable pieces. True uniform caps on each piece follow for *all* real radii by a single rational enlargement, and apply at each contributing vertical point. -/
theorem pieces (μ:Measure X) [IsFiniteMeasure μ] (K:Kernel X Y) [IsMarkovKernel K] {α:ℝ} (pos:0≤α)
    (ed:∀ᵐ x ∂μ,∀ᵐ y ∂K x,Good (K x) y α):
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
    exact hy
  · intro n r hr small w hw
    obtain ⟨q,l,u⟩:=exists_rat_btwn (by linarith:2*r<3*r)
    have posq:0<(q:ℝ):=(by linarith:0<2*r).trans l
    exact ((measure_mono (ball_subset_ball l.le)).trans (hw q posq (u.trans small))).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow posq.le u.le pos))

#print axioms pieces
#print axioms of_exact
#print axioms lawSet
end ConditionalPowers.OriginalGraphRationalProfile
