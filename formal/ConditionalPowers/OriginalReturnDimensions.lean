import ConditionalPowers.OriginalGraphBoxSource
import ConditionalPowers.OriginalGraphConfigurations
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalReturnDimensions
open FibreMeasure OriginalGraphSetPass OriginalGraphFiniteStep
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem mass (μ:Measure E) [IsProbabilityMeasure μ] (S:Set E) (car:∀ᵐ z ∂μ,z∈S) {d:ℝ} (ed:exactLocal μ d):
    ENNReal.ofReal d≤dimH S:=by
  apply mass_lower μ ed
  intro zero
  have h:μ univ≤μ S:=measure_mono_ae (car.mono (fun _ hx _=>hx))
  simp [zero] at h
/-- The compact return and countable box inputs also determine the actual dimension of every Cartesian power, including n=0. -/
theorem powers (S:Set E) {t:ℝ} (nt:0≤t) (parts:ℕ→Set E) (inc:S⊆⋃ j,parts j)
    (box:∀ j,BoxProducts.coversAtMost (parts j) ⟨t,nt⟩) (μ:ℕ→Measure E) [∀ j,IsProbabilityMeasure (μ j)]
    (car:∀ j,∀ᵐ x ∂μ j,x∈S) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t)) (ed:∀ j,exactLocal (μ j) (d j)) (n:ℕ):
    dimH (tuples n S)=ENNReal.ofReal (n*t):=by
  apply le_antisymm
  · simpa [tuples,BoxProducts.powerSet,Set.pi] using OriginalGraphBoxSource.powers S parts inc nt box n
  · have cv:Tendsto (fun j=>ENNReal.ofReal (n*d j)) atTop (𝓝 (ENNReal.ofReal (n*t))):=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul lim)
    exact le_of_tendsto cv (Eventually.of_forall fun j=>mass (config (μ j) n) (tuples n S) (carried _ (car j) n) (OriginalGraphConfigurations.exact _ (ed j) n))
theorem original (S:Set E) {t:ℝ} (nt:0≤t) (parts:ℕ→Set E) (inc:S⊆⋃ j,parts j)
    (box:∀ j,BoxProducts.coversAtMost (parts j) ⟨t,nt⟩) (μ:ℕ→Measure E) [∀ j,IsProbabilityMeasure (μ j)]
    (car:∀ j,∀ᵐ x ∂μ j,x∈S) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t)) (ed:∀ j,exactLocal (μ j) (d j)):
    dimH S=ENNReal.ofReal t:=by
  let p:(Fin 1→E)→L[ℝ]E:=ContinuousLinearMap.proj (R:=ℝ) 0
  have eq:p '' tuples 1 S=S:=by
    ext x;constructor
    · rintro ⟨v,h,rfl⟩;exact h 0 (mem_univ _)
    · intro h;exact ⟨fun _=>x,fun _ _=>h,rfl⟩
  refine le_antisymm ?_ (le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim) (Eventually.of_forall fun j=>mass _ S (car j) (ed j)))
  calc dimH S=dimH (p '' tuples 1 S):=congrArg dimH eq.symm
       _≤dimH (tuples 1 S):=p.lipschitz.dimH_image_le _
       _=ENNReal.ofReal t:=by simpa using powers S nt parts inc box μ car d lim ed 1
#print axioms powers
#print axioms original
end ConditionalPowers.OriginalReturnDimensions
