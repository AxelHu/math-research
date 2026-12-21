import CutOverlaps.Height

/-! Apply the localization and per-proposal tests directly at
the manuscript height. A false proposal in the tested band
automatically has nonzero map difference. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components

variable {A X : Type*} [MeasurableSpace A] [MetricSpace X] [CompactSpace X]
    [Fintype A] {f : A → Action X} {b N a D M : ℕ} {B C β : ℝ}
    {Q : Measure (Path A)} {P O : Cells (Path A)} {U : Set (Path A)}

def difference (f : A → Action X) (b : ℕ) (u v : Path A) :=
  dist (multiply f b u) (multiply f b v)

def ProductTests.of_height (center : X) (factor : ℝ≥0)
    (lower : 1 ≤ (factor:ℝ)) (upper : (factor:ℝ) ≤ 2^(D*N))
    (base : 0 ≤ B) (loss : 0 ≤ C) (enough : 1+C*(1+B) ≤ D)
    (n : 1 ≤ N) (small : 1+B ≤ N)
    (R : Path A → Path A → ℝ)
    (bounded : ∀ u ∈ U, ∀ v ∈ U, 0 < difference f b u v →
      0 < R u v ∧ R u v ≤ (2:ℝ)^B)
    (loc : ∀ u ∈ U, ∀ v ∈ U, permitted a N (R u v) (difference f b u v) →
      difference f b u v * tolerance (C*N*height (R u v) (difference f b u v)) ≤
        dist ((multiply f b u).map center) ((multiply f b v).map center))
    (probe : ∀ k : ℕ, D*N ≤ k → 2*k+D*N ≤ M → ∀ u ∈ U,
      ∃ E, ∃ mE : MeasurableSet E, O.refines (Cells.flag E mE) ∧
        (∀ v ∈ U, block 0 b v = block 0 b u →
          β * Q.real (P.atPoint v) ≤ Q.real (E ∩ P.atPoint v)) ∧
        (∀ v ∈ U, permitted a N (R u v) (difference f b u v) →
          tolerance ((k:ℝ)+width A*N) ≤ gap f b center factor u v →
          gap f b center factor u v ≤ tolerance k →
          Q.real (E ∩ P.atPoint v) ≤ tolerance (rare A*N) * Q.real (P.atPoint v))) :
    ProductTests f Q P O U b N a D M β := by
  refine ⟨center,factor,lower,upper,?_,?_⟩
  · intro u hu v hv t nn size apart
    obtain ⟨pos,bound⟩ := bounded u hu v hv ((tolerance_pos _).trans_le apart)
    exact (localized_height n nn pos bound apart base loss enough).trans
      (loc u hu v hv (permit n small pos bound size apart))
  intro k lo hi u hu
  obtain ⟨E,mE,read,yes,no⟩ := probe k lo hi u hu
  refine ⟨E,mE,read,yes,?_⟩
  intro v hv allowed low high
  refine no v hv ?_ low high
  have positive : 0 < difference f b u v := by
    have pos := (tolerance_pos _).trans_le (low.trans (gap_upper upper))
    exact pos_of_mul_pos_right pos (by positivity)
  rcases allowed with exactMode|apart
  · exact ⟨positive,Or.inl exactMode⟩
  obtain ⟨pos,bound⟩ := bounded u hu v hv positive
  exact permit n small pos bound (Or.inr le_rfl) apart

end CutOverlaps.Geometric
