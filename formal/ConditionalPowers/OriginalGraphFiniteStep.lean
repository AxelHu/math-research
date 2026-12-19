import ConditionalPowers.OriginalGraphExactStep
import ConditionalPowers.OriginalGraphTransfer
import ConditionalPowers.OriginalGraphConfigurations
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ProbabilityTheory
namespace ConditionalPowers.OriginalGraphFiniteStep
open FibreMeasure
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
abbrev config (μ:Measure E) (n:ℕ):Measure (Fin n→E):=Measure.pi fun _=>μ
def good (μ:Measure E) [IsProbabilityMeasure μ] {n k:ℕ} (t:ℝ) (f:(Fin n→E)→Fin k→ℝ):Prop:=
  (config μ n).map f≪volume ∧ ∀ᵐ u ∂(config μ n).map f,exactLocal (condDistrib id f (config μ n) u) (n*t-k)
def add {n k s:ℕ} (f:(Fin n→E)→Fin k→ℝ) (g:((Fin n→E)×E)→Fin s→ℝ):(Fin (n+1)→E)→Fin (k+s)→ℝ:=
  (OriginalGraphOutputChart.chart k s) ∘ (fun z=>(f z.1,g z)) ∘ (OriginalGraphSourceChart.chart n).symm
private theorem posterior_congr {Z W:Type*} [MetricSpace Z] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace W]
    {m m':Measure Z} [IsFiniteMeasure m] [IsFiniteMeasure m'] (eq:m=m') (F:Z→W) {a:ℝ}
    (h:∀ᵐ w ∂m.map F,exactLocal (condDistrib id F m w) a):∀ᵐ w ∂m'.map F,exactLocal (condDistrib id F m' w) a:=by subst m';exact h
/-- The graph step on the actual Euclidean configuration and edge-list spaces (not nested pairs). A zero-edge star is handled without any star assumption. -/
theorem next {n k s:ℕ} (μ:Measure E) [IsProbabilityMeasure μ] {t:ℝ} (et:exactLocal μ t) (lt:(s:ℝ)<t)
    (f:(Fin n→E)→Fin k→ℝ) (g:((Fin n→E)×E)→Fin s→ℝ) (mf:Measurable f) (mg:Measurable g) (old:good μ t f)
    (lip:∀ R:ℕ,∃ L:ℝ≥0,LipschitzOnWith L (fun z:(Fin n→E)×E=>(f z.1,g z)) {z|‖z‖≤R})
    (stars:s≠0 → ∀ᵐ x ∂config μ n,μ.map (fun y=>g (x,y))≪volume ∧ ∀ᵐ v ∂μ.map (fun y=>g (x,y)),exactLocal (condDistrib id (fun y=>g (x,y)) μ v) (t-s)):
    good μ t (add f g):=by
  classical
  let η:=config μ n
  letI:IsProbabilityMeasure η:=inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _:Fin n=>μ))
  let π:=η.prod μ
  let H:=fun z:(Fin n→E)×E=>(f z.1,g z)
  let e:=OriginalGraphSourceChart.chart (E:=E) n
  let q:=OriginalGraphOutputChart.chart k s
  have law:π.map e=config μ (n+1):=(OriginalGraphSourceChart.law n μ).map_eq
  have a:∀ᵐ x ∂η,μ.map (fun y=>g (x,y))≪volume ∧ ∀ᵐ v ∂μ.map (fun y=>g (x,y)),exactLocal (condDistrib id (fun y=>g (x,y)) μ v) (t-s):=by
    by_cases h:s=0
    · subst s;apply ae_of_all;intro x
      obtain ⟨v,eq⟩:=OriginalGraphEmpty.no_edges μ (fun y=>g (x,y))
      refine ⟨v ▸ Measure.AbsolutelyContinuous.rfl,?_⟩
      filter_upwards [eq] with w hw;simpa [hw] using et
    · exact stars h
  obtain ⟨ac,ed⟩:=OriginalGraphExactStep.append η μ f g mf mg (OriginalGraphConfigurations.exact μ et n) et lt old.1 old.2 a
    (fun R:ℕ=>{z|‖z‖≤R}) (fun _=>measurableSet_le measurable_norm measurable_const)
    (ae_of_all _ (fun z=>by obtain ⟨N,hN⟩:=exists_nat_ge ‖z‖;exact mem_iUnion.mpr ⟨N,hN⟩)) lip
  have mH:Measurable H:=(mf.comp measurable_fst).prodMk mg
  have lawH:(config μ (n+1)).map (add f g)=(π.map H).map q:=by
    change (config μ (n+1)).map (q ∘ H ∘ e.symm)=_
    rw [←law,Measure.map_map (q.measurable.comp (mH.comp e.symm.measurable)) e.measurable,Measure.map_map q.measurable mH]
    apply congrArg (fun m:((Fin n→E)×E)→Fin (k+s)→ℝ=>π.map m);funext z;simp
  refine ⟨?_,?_⟩
  · rw [lawH,←(OriginalGraphOutputChart.volume_chart k s).map_eq];exact ac.map q.measurable
  · have tr:=OriginalGraphTransfer.exact π H mH e (OriginalGraphSourceChart.isometry n) q ed
    have tr':=posterior_congr law (add f g) tr
    have num:((n+1:ℕ):ℝ)*t-(k+s:ℕ)=(n:ℝ)*t+t-(k+s:ℕ):=by push_cast;ring
    rw [num];exact tr'
#print axioms next
end ConditionalPowers.OriginalGraphFiniteStep
