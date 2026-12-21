import CutOverlaps.LocalizedEvaluation

/-! The remaining geometric input for an individual cell is now
a test of a single proposal in the designated distance band.
Localization and the probability of good words are handled separately. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [Fintype A] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    [CompactSpace I] [CompactSpace J] {r : RegularSystem g I J}
    {b m N a D M : ℕ} {B L β : ℝ} {H : Word A m}
    {Q : Measure (Path A)} {P O : Cells (Path A)} {U : Set (Path A)}

structure Probes (r : RegularSystem g I J) (H : Word A m)
    (Q : Measure (Path A)) (P O : Cells (Path A)) (U : Set (Path A))
    (b N a D M : ℕ) (β : ℝ) where
  x : I
  factor : ℝ≥0
  lower : 1 ≤ (factor:ℝ)
  upper : (factor:ℝ) ≤ 2^(D*N)
  probe : ∀ k : ℕ, D*N ≤ k → 2*k+D*N ≤ M → ∀ u ∈ U,
    ∃ E, ∃ mE : MeasurableSet E, O.refines (Cells.flag E mE) ∧
      (∀ v ∈ U, block 0 b v = block 0 b u →
        β * Q.real (P.atPoint v) ≤ Q.real (E ∩ P.atPoint v)) ∧
      (∀ v ∈ U, permitted a N (difference r.outer b u v) (difference r.inner b u v) →
        tolerance ((k:ℝ)+width A*N) ≤ gap r.inner b (centerAt r H x) factor u v →
        gap r.inner b (centerAt r H x) factor u v ≤ tolerance k →
        Q.real (E ∩ P.atPoint v) ≤ tolerance (rare A*N) * Q.real (P.atPoint v))

def Probes.tests (s : Probes r H Q P O U b N a D M β)
    (loc : Localized r (a+3) N b L H) (ha : 0 < a)
    (base : 0 ≤ B) (loss : 0 ≤ L) (enough : 1+L*(1+B) ≤ D)
    (n : 1 ≤ N) (small : 1+B ≤ N)
    (bounded : ∀ u v : Path A, 0 < difference r.inner b u v →
      0 < difference r.outer b u v ∧ difference r.outer b u v ≤ (2:ℝ)^B) :
    ProductTests r.inner Q P O U b N a D M β :=
  ProductTests.of_height (centerAt r H s.x) s.factor s.lower s.upper
    base loss enough n small (difference r.outer b)
    (fun u _ v _ => bounded u v) (fun u _ v _ => loc.evaluation ha s.x u v) s.probe

end CutOverlaps.Geometric
