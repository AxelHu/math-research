import ConditionalPowers.OriginalGraphFiniteStep
import ConditionalPowers.OriginalProjectionFibres
import ConditionalPowers.GraphUpper
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalGraphSetPass
open FibreMeasure OriginalGraphFiniteStep
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def tuples (a:ℕ) (Y:Set E):Set (Fin a→E):=univ.pi fun _=>Y
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem carried (μ:Measure E) [IsProbabilityMeasure μ] {C:Set E} (p:∀ᵐ x ∂μ,x∈C) (n:ℕ):
    ∀ᵐ z ∂config μ n,z∈tuples n C:=by
  have h:∀ᵐ z ∂config μ n,∀ i:Fin n,z i∈C:=ae_all_iff.mpr (fun i=>(measurePreserving_eval (fun _:Fin n=>μ) i).quasiMeasurePreserving.ae p)
  exact h.mono fun _ hx i _=>hx i
def SetLaw {n k:ℕ} (Y:Set E) (t:ℝ) (F:(Fin n→E)→Fin k→ℝ):Prop:=
  0<volume (F '' tuples n Y) ∧ essSup (fun z=>dimH (tuples n Y∩F ⁻¹' {z})) (volume:Measure (Fin k→ℝ))=ENNReal.ofReal (n*t-k)
/-- A fixed pin tuple which works for all the compact source approximants enjoys positive configuration volume and the sharp essential supremum of dimensions. The approximants need not realize the limiting dimension. -/
theorem fixed {n k:ℕ} (Y:Set E) (t:ℝ) (F:(Fin n→E)→Fin k→ℝ) (cf:Continuous F) (lip:LocallyLipschitzOn (tuples n Y) F)
    (μ:ℕ→Measure E) [∀ j,IsProbabilityMeasure (μ j)] (C:ℕ→Set E) (comp:∀ j,IsCompact (C j)) (sub:∀ j,C j⊆Y)
    (car:∀ j,∀ᵐ x ∂μ j,x∈C j) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t)) (growth:dimH (tuples n Y)≤ENNReal.ofReal (n*t))
    (h:∀ j,good (μ j) (d j) F):SetLaw Y t F:=by
  have one j:=OriginalProjectionFibres.lower (config (μ j) n) F cf volume (h j).1 (tuples n Y) (tuples n (C j))
    (isCompact_univ_pi (fun _=>comp j)) (fun _ hx i hi=>sub j (hx i hi)) (carried _ (car j) n) _ (h j).2
  refine ⟨(one 0).1,le_antisymm ?_ ?_⟩
  · apply (Coarea.essSup_fibre_locally lip).trans
    apply (tsub_le_tsub_right growth _).trans
    rw [ENNReal.ofReal_sub _ (Nat.cast_nonneg k)];simp
  · have cv:Tendsto (fun j=>ENNReal.ofReal (n*d j-k)) atTop (𝓝 (ENNReal.ofReal (n*t-k))):=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds.mul lim).sub_const (k:ℝ))
    exact le_of_tendsto cv (Eventually.of_forall fun j=>(one j).2)
theorem noAtoms (μ:Measure E) [IsFiniteMeasure μ] {t:ℝ} (ed:exactLocal μ t) (pos:0<t):NoAtoms μ:=by
  constructor;intro x
  by_contra h
  have q:=mass_lower μ ed (s:={x}) h
  rw [dimH_singleton] at q
  exact (ENNReal.ofReal_pos.mpr pos).not_ge q
#print axioms carried
#print axioms fixed
#print axioms noAtoms
end ConditionalPowers.OriginalGraphSetPass
