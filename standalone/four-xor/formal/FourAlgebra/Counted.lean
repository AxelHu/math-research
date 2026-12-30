module

public import FourAlgebra.Standard
public import FourCount.Triple

@[expose] public section

/-! # Unconditional existence for the four mixed orders -/

namespace FourAlgebra

theorem triple_count : TripleCount := by
  intro n hn hd H hu hs
  exact FourCount.exists_triple hn hd H hu hs

/-- A pair of perfect alternating forms with perfect sum on each of the
specified groups. Every pair of polarizations differs by a map whose
image has order strictly larger than 2^k. -/
theorem exists_pair {k : ℕ} (hk : 0 < k) :
    ∃ (H : Mat (1024*k)) (M : Operator (1024*k)), GoodPair H M k :=
  from_count triple_count hk

end FourAlgebra
