import ConditionalPowers.OriginalGraphFiniteStep
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ProbabilityTheory
namespace ConditionalPowers.OriginalGraphOrdered
open FibreMeasure OriginalGraphFiniteStep
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- A finite recorded construction order. Each new component can depend on all the OLD free vertices, and a different number of edges can be added at each stage. The only conditional probabilistic input is the single new star, for almost every old tuple, never a pre-established full graph posterior. -/
inductive Order (μ:Measure E) [IsProbabilityMeasure μ] (t:ℝ) (K:ℕ):{n k:ℕ}→((Fin n→E)→Fin k→ℝ)→Prop
  | empty:Order μ t K (fun _:(Fin 0→E)=> (0:Fin 0→ℝ))
  | snoc {n k s:ℕ} {f:(Fin n→E)→Fin k→ℝ} (hist:Order μ t K f)
      (g:((Fin n→E)×E)→Fin s→ℝ) (mg:Measurable g) (bound:s≤K)
      (lip:∀ R:ℕ,∃ L:ℝ≥0,LipschitzOnWith L (fun z:(Fin n→E)×E=>(f z.1,g z)) {z|‖z‖≤R})
      (stars:s≠0 → ∀ᵐ x ∂config μ n,μ.map (fun y=>g (x,y))≪volume ∧ ∀ᵐ v ∂μ.map (fun y=>g (x,y)),exactLocal (condDistrib id (fun y=>g (x,y)) μ v) (t-s)):
      Order μ t K (add f g)
/-- Iterate through every vertex of the original-size finite configuration: the law is absolutely continuous, and the actual conditional dimension is n*t-e. -/
theorem finite (μ:Measure E) [IsProbabilityMeasure μ] {t:ℝ} (et:exactLocal μ t) {K:ℕ} (large:(K:ℝ)<t) {n k:ℕ} {F:(Fin n→E)→Fin k→ℝ} (order:Order μ t K F):
    Measurable F ∧ good μ t F:=by
  induction order with
  | empty =>
    refine ⟨measurable_const,?_⟩
    let m:=config μ 0
    letI:IsProbabilityMeasure m:=inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _:Fin 0=>μ))
    obtain ⟨v,_⟩:=OriginalGraphEmpty.no_edges m (fun _=>(0:Fin 0→ℝ))
    refine ⟨v ▸ Measure.AbsolutelyContinuous.rfl,?_⟩
    apply ae_of_all;intro w
    simp only [Nat.cast_zero,zero_mul,sub_zero];exact OriginalGraphEmpty.zero_dimension _
  | snoc hist g mg bound lip stars ih =>
    refine ⟨?_,next μ et (lt_of_le_of_lt (by exact_mod_cast bound) large) _ _ ih.1 mg ih.2 lip stars⟩
    exact (OriginalGraphOutputChart.chart _ _).measurable.comp (((ih.1.comp measurable_fst).prodMk mg).comp (OriginalGraphSourceChart.chart _).symm.measurable)
#print axioms finite
end ConditionalPowers.OriginalGraphOrdered
