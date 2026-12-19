import ConditionalPowers.OriginalDistinctPins
import ConditionalPowers.OriginalPinnedGraph
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalGraphSetLaw
open FibreMeasure OriginalGraphSetPass OriginalGraphFiniteStep
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Full-dimensional set of DISTINCT pins which work simultaneously for all approximating variable laws. The greatest fibre dimension is a Lebesgue essential supremum and no dimension maximizing law is required. -/
theorem pass {a n k K:ℕ} (Y:Set E) (t:ℝ) (F:(Fin a→E)→(Fin n→E)→Fin k→ℝ) (cf:∀ p,Continuous (F p))
    (lip:∀ p,LocallyLipschitzOn (tuples n Y) (F p))
    (μ:ℕ→Measure E) [∀ j,IsProbabilityMeasure (μ j)] (C:ℕ→Set E) (comp:∀ j,IsCompact (C j))
    (sub:∀ j,C j⊆Y) (car:∀ j,∀ᵐ x ∂μ j,x∈C j) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (src:∀ j,exactLocal (μ j) (d j)) (large:∀ j,(K:ℝ)<d j)
    (growA:dimH (tuples a Y)≤ENNReal.ofReal (a*t)) (growN:dimH (tuples n Y)≤ENNReal.ofReal (n*t))
    (stars:∀ i j,OriginalPinnedGraph.Build (fun _:Fin a=>μ i) (μ j) (d j) K F):
    let P:={p∈tuples a Y|Injective p ∧ SetLaw Y t (F p)}
    dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  classical
  intro P
  have carriedP (i:ℕ):∀ᵐ p ∂config (μ i) a,p∈P:=by
    letI:NoAtoms (μ i):=noAtoms _ (src i) ((Nat.cast_nonneg K).trans_lt (large i))
    have all:∀ᵐ p ∂config (μ i) a,∀ j:ℕ,good (μ j) (d j) (F p):=ae_all_iff.mpr fun j=>OriginalPinnedGraph.law _ _ (src j) (large j) (stars i j)
    have c:=carried (μ i) ((car i).mono (fun _ h=>sub i h)) a
    filter_upwards [all,c,OriginalDistinctPins.distinct (μ i) a] with p hp cp dis
    exact ⟨cp,dis,fixed Y t (F p) (cf p) (lip p) μ C comp sub car d lim growN hp⟩
  have pos i:config (μ i) a P≠0:=by
    intro z
    have h:(config (μ i) a) univ≤(config (μ i) a) P:=measure_mono_ae ((carriedP i).mono (fun _ hx _=>hx))
    simp [z] at h
  refine ⟨le_antisymm ((dimH_mono (show P⊆tuples a Y from fun _ h=>h.1)).trans growA) ?_,?_⟩
  · have cv:Tendsto (fun i=>ENNReal.ofReal (a*d i)) atTop (𝓝 (ENNReal.ofReal (a*t))):=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul lim)
    exact le_of_tendsto cv (Eventually.of_forall fun i=>mass_lower _ (OriginalGraphConfigurations.exact _ (src i) a) (pos i))
  · by_contra h;exact pos 0 (by simp [Set.not_nonempty_iff_eq_empty.mp h])
#print axioms pass
end ConditionalPowers.OriginalGraphSetLaw
