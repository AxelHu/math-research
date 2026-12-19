import ConditionalPowers.OriginalGraphOrdered
import ConditionalPowers.OriginalGraphNeighbors
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ProbabilityTheory
namespace ConditionalPowers.OriginalPinnedGraph
open FibreMeasure OriginalGraphFiniteStep
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def newEdges {a n s:ℕ} (j:Fin s↪Fin a⊕Fin n) (g:(Fin s→E)→E→Fin s→ℝ) (pins:Fin a→E) (z:(Fin n→E)×E):Fin s→ℝ:=
  g ((Sum.elim pins z.1) ∘ j) z.2
def mixed {a n:ℕ} (m:Fin a→Measure E) (μ:Measure E):Fin a⊕Fin n→Measure E:=Sum.elim m (fun _=>μ)
instance {a n:ℕ} (m:Fin a→Measure E) [∀ i,IsProbabilityMeasure (m i)] (μ:Measure E) [IsProbabilityMeasure μ] (i:Fin a⊕Fin n):IsProbabilityMeasure (mixed m μ i):=by
  cases i with
  | inl i=>exact inferInstanceAs (IsProbabilityMeasure (m i))
  | inr i=>exact inferInstanceAs (IsProbabilityMeasure μ)
/-- Induction data with distinct earlier neighbors and with the single-star theorem stated ONLY on the independent selected-pins law, not on histories or previously observed edges. -/
inductive Build {a:ℕ} (m:Fin a→Measure E) [∀ i,IsProbabilityMeasure (m i)] (μ:Measure E) [IsProbabilityMeasure μ] (t:ℝ) (K:ℕ):{n k:ℕ}→((Fin a→E)→(Fin n→E)→Fin k→ℝ)→Prop
  | empty:Build m μ t K (fun _ _=>(0:Fin 0→ℝ) : (Fin a→E)→(Fin 0→E)→Fin 0→ℝ)
  | snoc {n k s:ℕ} {F:(Fin a→E)→(Fin n→E)→Fin k→ℝ} (prev:Build m μ t K F)
      (j:Fin s↪Fin a⊕Fin n) (g:(Fin s→E)→E→Fin s→ℝ) (meas:∀ p,Measurable (newEdges j g p)) (bound:s≤K)
      (lip:∀ p R,∃ L:ℝ≥0,LipschitzOnWith L (fun z:(Fin n→E)×E=>(F p z.1,newEdges j g p z)) {z|‖z‖≤(R:ℕ)})
      (star:s≠0 → ∀ᵐ u ∂Measure.pi (fun i=>mixed m μ (j i)),μ.map (g u)≪volume ∧ ∀ᵐ v ∂μ.map (g u),exactLocal (condDistrib id (g u) μ v) (t-s)):
      Build m μ t K (fun p=>add (F p) (newEdges j g p))
theorem orders {a n k K:ℕ} (m:Fin a→Measure E) [∀ i,IsProbabilityMeasure (m i)] (μ:Measure E) [IsProbabilityMeasure μ]
    {t:ℝ} {F:(Fin a→E)→(Fin n→E)→Fin k→ℝ} (h:Build m μ t K F):∀ᵐ p ∂Measure.pi m,OriginalGraphOrdered.Order μ t K (F p):=by
  induction h with
  | empty=>exact ae_of_all _ fun _=>.empty
  | @snoc n k s F prev j g mg bound lip star ih =>
    by_cases eq:s=0
    · exact ih.mono fun p op=>.snoc op _ (mg p) bound (lip p) (fun ne=>(ne eq).elim)
    · have pair:=OriginalGraphNeighbors.pin_fubini (mixed m μ) j _ (star eq)
      filter_upwards [ih,pair] with p hp hv
      exact .snoc hp _ (mg p) bound (lip p) (fun _=>hv)
/-- The finite graph law for almost every initial pin tuple, including a=0. No graph density, graph conditional, shared neighbor independence after conditioning or joint regularity of a family of single-star dimensions has been assumed. -/
theorem law {a n k K:ℕ} (m:Fin a→Measure E) [∀ i,IsProbabilityMeasure (m i)] (μ:Measure E) [IsProbabilityMeasure μ]
    {t:ℝ} (et:exactLocal μ t) (large:(K:ℝ)<t) {F:(Fin a→E)→(Fin n→E)→Fin k→ℝ} (h:Build m μ t K F):
    ∀ᵐ p ∂Measure.pi m,good μ t (F p):=(orders m μ h).mono fun _ h=>(OriginalGraphOrdered.finite μ et large h).2
#print axioms orders
#print axioms law
end ConditionalPowers.OriginalPinnedGraph
