import CutOverlaps.DecisionAtoms

/-! A proposed cut is tested under the unrestricted reference
experiment. Its bounds are only required for the words and
continuations meeting the retained event. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Decision

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S} [IsProbabilityMeasure σ]
    {O : Cells (Path A × S)} {D L : Set (Path A × S)}

abbrev decisionFloor (A : Type*) [Fintype A] (N : ℕ) :=
  wordFloor (Fintype.card A) N / 2

structure Proposal (a : Selection e j b N β) (σ : Measure S) (O : Cells (Path A × S))
    (D L : Set (Path A × S)) where
  E : Set (Path A × S)
  measurable : MeasurableSet E
  read : O.refines (Cells.flag E measurable)
  small : 2 * (a.sample.prod σ).real (D ∩ L) ≤ (a.sample.prod σ).real D
  hit : ∃ x ∈ D ∩ L, x.1 ∈ a.T
  correct : ∀ x ∈ D ∩ L, x.1 ∈ a.T →
    β * ((experiment p b (ν j)).prod σ).real (Prod.fst ⁻¹' a.WH.atPoint x.1) ≤
      ((experiment p b (ν j)).prod σ).real (E ∩ (Prod.fst ⁻¹' a.WH.atPoint x.1))
  incorrect : ∀ x ∈ D ∩ Lᶜ, x.1 ∈ a.T →
    ((experiment p b (ν j)).prod σ).real (E ∩ (Prod.fst ⁻¹' a.WH.atPoint x.1)) ≤
      (decisionFloor A N / 2) *
        ((experiment p b (ν j)).prod σ).real (Prod.fst ⁻¹' a.WH.atPoint x.1)

namespace Proposal

variable (t : Proposal a σ O D L)

theorem true_rate (mD : MeasurableSet D) (mL : MeasurableSet L)
    (stable : Stable (a.WH.read measurable_fst) (D ∩ L)) :
    β/2 * (a.sample.prod σ).real (D ∩ L) ≤
      (a.sample.prod σ).real ((D ∩ t.E) ∩ L) := by
  have h := stable.aggregate (mD.inter mL) MeasurableSet.univ t.measurable
    (a.supported σ) (u := β/2) (v := 1) (fun x hx live => by
      rw [univ_inter,one_mul]
      exact a.correct σ live (t.correct x hx live))
  rw [univ_inter,one_mul,←inter_assoc,inter_comm t.E D] at h
  exact h

theorem false_rate (mD : MeasurableSet D) (mL : MeasurableSet L)
    (stable : Stable (a.WH.read measurable_fst) (D ∩ Lᶜ)) :
    (a.sample.prod σ).real ((D ∩ t.E) ∩ Lᶜ) ≤
      decisionFloor A N * (a.sample.prod σ).real (D ∩ Lᶜ) := by
  have h := stable.aggregate (mD.inter mL.compl) t.measurable MeasurableSet.univ
    (a.supported σ) (u := 1) (v := decisionFloor A N) (fun x hx live => by
      rw [univ_inter,one_mul]
      have r := a.incorrect (δ := decisionFloor A N / 2) σ live
        (div_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) (by norm_num))
        (t.incorrect x hx live)
      rw [show (2:ℝ) * (decisionFloor A N / 2) = decisionFloor A N by ring] at r
      exact r)
  rw [univ_inter,one_mul,←inter_assoc,inter_comm t.E D] at h
  exact h

end Proposal
end CutOverlaps.Grid
