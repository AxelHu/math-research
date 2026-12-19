import ConditionalPowers.RealStopTree
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
open scoped Classical
namespace ConditionalPowers.FixedFreshAtoms
variable {X Q : Type*} [MeasurableSpace X] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]

/-- Every positive event determined by the same bounded fresh window
has a uniform positive mass, including when original letters of mass
zero have not been deleted from the alphabet. The event may itself be
chosen after observing an arbitrarily long past. -/
theorem lower_bound (μ : Measure X) [IsFiniteMeasure μ] (r : X→Q) (hr : Measurable r) :
    ∃ a : ℝ, 0<a ∧ a≤1 ∧ ∀ S : Set Q,0<μ.real (r ⁻¹' S) → a≤μ.real (r ⁻¹' S) := by
  classical
  let p := fun i:Q=>μ.real (r ⁻¹' {i})
  let C : ℝ := 1+∑ i,(p i)⁻¹
  have hp i : 0≤p i := measureReal_nonneg
  have hsum : 0≤∑ i,(p i)⁻¹ := sum_nonneg (fun i _=>inv_nonneg.mpr (hp i))
  have hc : 1≤C := by dsimp [C];linarith
  have hC : 0<C := zero_lt_one.trans_le hc
  refine ⟨C⁻¹,inv_pos.mpr hC,(inv_le_one₀ hC).mpr hc,?_⟩
  intro S h
  let A := S.toFinset
  have h' := sum_measureReal_preimage_singleton (μ:=μ) (f:=r) A (fun i _=>hr (measurableSet_singleton i))
  have H : ∑ i∈A,p i=μ.real (r ⁻¹' S) := by simpa [A,p] using h'
  obtain ⟨i,hi,hpi⟩ : ∃ i∈A,0<p i := by
    by_contra! hn
    have := sum_nonpos hn
    linarith
  have c : (p i)⁻¹≤C := by
    have hs := Finset.single_le_sum (f:=fun j:Q=>(p j)⁻¹) (fun j _=>inv_nonneg.mpr (hp j)) (mem_univ i)
    dsimp [C]
    linarith
  rw [← H]
  exact (inv_le_of_inv_le₀ hpi c).trans (Finset.single_le_sum (fun j _=>hp j) hi)
#print axioms lower_bound
end ConditionalPowers.FixedFreshAtoms
