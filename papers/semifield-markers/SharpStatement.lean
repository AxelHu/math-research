import SemifieldMarkers

/-! The half-dimensional example and the exact matching equation in the
form used by the paper. -/

open SemifieldMarkers SemifieldMarkers.Sharp
open Module

variable {f k E : Type*} [Field f] [Field k] [Field E] [Algebra f k] [Algebra k E]
  [Algebra f E] [IsScalarTower f k E] [Finite f] [Finite k] [Finite E]

example (r : ℕ) [NeZero r] (he : finrank k E = 2*r) (h2 : (2:E) ≠ 0) :
    ∃ (S : IntermediateField k E) (c : E),
      finrank k S = r ∧ finrank S E = 2 ∧ c ≠ 0 ∧
      (∀ s : S, Algebra.trace f E (c * (s:E)) = 0) ∧
      (∃ x : E, Algebra.trace f E (c*x) = 1) ∧
      Sidon (graph (S:Set E)) ∧ Sidon (graph (kept f c)) ∧
      Disjoint (diffs (graph (S:Set E))) (diffs (graph (kept f c))) :=
  sharp_every_even r he h2
