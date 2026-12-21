import CutOverlaps.GridCost
import CutOverlaps.CellProjection

/-! Reduction of a tree entropy to leaf tests and a letter trace.
The leaf estimate and the reference facts are stated separately
so that choices of the retained experiment need no assumptions
about independence after restriction. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Grid
open Cells

variable {Ω : Type*} [MeasurableSpace Ω]

structure Analysis (μ Q ν : Measure Ω) (W F V : Cells Ω) (K d : ℝ) (N : ℕ) where
  v : Observations Ω
  leaf : Cells Ω
  trace : Trace μ W v K d N
  reference : Dominates Q ν K
  actual : Dominates μ ν K
  future : Separate Q W ((v.J.pair v.S).pair v.Y)
  past : Separate Q v.past ((v.S.pair v.coarse).pair (W.pair v.J))
  rough : entropy ν univ v.coarse (F.pair ((v.J.pair v.S).pair v.Y)) ≤ K
  resolves : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, y ∈ ((F.pair v.H).pair leaf).atPoint x → y ∈ V.atPoint x
  tests : entropy ν univ leaf (F.pair v.H) ≤
    K * (1 + cmi ν W ((v.J.pair v.S).pair v.fine) F)

variable {μ Q ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    [IsFiniteMeasure ν] {W F V : Cells Ω} {K d : ℝ} {N : ℕ}

theorem Analysis.observation_cost (a : Analysis μ Q ν W F V K d N) (wf : W.refines F)
    (hk : 0 ≤ K) (hd : 0 ≤ d) :
    cmi ν W ((a.v.J.pair a.v.S).pair a.v.fine) F ≤ testCost K ((N:ℝ)*d) :=
  observation wf a.future a.past hk a.reference hk a.actual a.rough (a.trace.price hk hd)

theorem Analysis.tree_cost (a : Analysis μ Q ν W F V K d N)
    (wf : W.refines F) (wv : W.refines V) (hk : 0 ≤ K) (hd : 0 ≤ d) :
    entropy ν univ V F ≤ K / Real.log 2 + K * (1 + testCost K ((N:ℝ)*d)) := by
  have first := first_block wf a.v.includes a.future hk a.reference
  have b := a.tests.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (a.observation_cost wf hk hd)) hk)
  exact (leaf_covers wv a.resolves).trans (add_le_add first b)

variable {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} [IsFiniteMeasure ρ]
    {W₀ F₀ V₀ : Cells Λ} {π : Ω → Λ}

theorem projected_bound (meas : Measurable π)
    (a : Analysis μ Q ν (W₀.read meas) (F₀.read meas) (V₀.read meas) K d N)
    (wf : W₀.refines F₀) (wv : W₀.refines V₀)
    (hk : 0 ≤ K) (hd : 0 ≤ d)
    (words : ∀ x, ρ.real (W₀.atPoint x) ≤ K * (ν.map π).real (W₀.atPoint x)) :
    entropy ρ univ V₀ F₀ ≤ constant K * (1 + (N:ℝ)*d) := by
  have localCost := word_comparison hk words wv wf
  rw [←read_entropy meas] at localCost
  have b := a.tree_cost (read_refines meas wf) (read_refines meas wv) hk hd
  exact (localCost.trans (mul_le_mul_of_nonneg_left b hk)).trans
    (absorb hk (mul_nonneg (Nat.cast_nonneg _) hd))

end CutOverlaps.Grid
