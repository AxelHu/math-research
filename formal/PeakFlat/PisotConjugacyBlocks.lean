import PeakFlat.FiniteTraceCompletion

/-! A supplied Pisot tuple groups into finite number-field conjugacy blocks.
This file handles completion of these blocks and the zero exponential sum.
It does not assert the classification theorem producing the blocks. -/
noncomputable section
namespace PeakFlat.PisotConjugacyBlocks
open Finset Filter AlgebraicTraceCompletion FiniteTraceCompletion
open PeakFlat.DiscreteClockTraceInput PeakFlat.PeriodicEdgesFromTraces

structure ConjugacyBlock where
  field : Type
  fieldInstance : Field field
  numberFieldInstance : @NumberField field fieldInstance
  base : field
  coefficient : field
  baseIntegral : IsIntegral ℤ base
  large : Finset (field →ₐ[ℚ] ℂ)

attribute [instance] ConjugacyBlock.fieldInstance ConjugacyBlock.numberFieldInstance

def ConjugacyBlock.sequence (B : ConjugacyBlock) (n : ℕ) : ℝ :=
  (∑ σ∈B.large,σ B.coefficient*(σ B.base)^n).re

theorem ConjugacyBlock.approximation (B : ConjugacyBlock) {q : ℝ}
    (h : ∀ σ ∉ B.large,‖σ B.base‖≤q) :
    Nonempty (Approximation B.sequence q) := by
  obtain ⟨D,C,t,hD,hC,hT,hErr⟩ :=
    completed_trace_exists_from_embeddings B.field B.base B.coefficient B.baseIntegral B.large h
  exact ⟨⟨D,C,t,hD,hC,hT,hErr⟩⟩

def hasPisotBlocks (f : ℕ→ℝ) : Prop :=
  ∃ q : ℝ,0<q ∧ q<1 ∧ ∃ (N : ℕ) (B : Fin N→ConjugacyBlock),
    (∀ j σ,σ ∉ (B j).large → ‖σ (B j).base‖≤q) ∧
    (∀ n,f n=∑ j,(B j).sequence n)

theorem zero_hasPisotBlocks : hasPisotBlocks (fun _=>0) := by
  refine ⟨1/2,by norm_num,by norm_num,0,Fin.elim0,?_,?_⟩
  · intro j
    exact Fin.elim0 j
  · intro n
    simp

theorem hasPisotBlocks_approximation {f : ℕ→ℝ} (h : hasPisotBlocks f) :
    ∃ q : ℝ,0<q ∧ q<1 ∧ Nonempty (Approximation f q) := by
  obtain ⟨q,hq,hq₁,N,B,hB,hEq⟩ := h
  refine ⟨q,hq,hq₁,?_⟩
  have H := finite_sum_approximation (univ : Finset (Fin N)) (fun j=>(B j).sequence)
    (fun j _=>(B j).approximation (hB j))
  rw [show f=(fun n=>∑ j,(B j).sequence n) from funext hEq]
  exact H

theorem clock_trace_input_from_pisot_blocks {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K I : Type*} [Fintype K] [Fintype I] (ω : ℤ→K→V) (b : I→V)
    (h : ∀ L : ℕ,0<L →
      (∀ k i,Summable (fun n : ℕ=>|phaseLag ω b L k i n-(round (phaseLag ω b L k i n):ℝ)|^2)) →
      ∀ k i,hasPisotBlocks (phaseLag ω b L k i)) :
    tracesOfSquareSummableIntegerLags ω b := by
  exact arithmetic_input_of_trace_blocks ω b
    (fun L hL hSq k i=>hasPisotBlocks_approximation (h L hL hSq k i))

#print axioms clock_trace_input_from_pisot_blocks
end PeakFlat.PisotConjugacyBlocks
