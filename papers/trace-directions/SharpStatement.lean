import TraceDirections

/-! External statement checking the actual finite sharpness examples in §1,
and the signed/translated parabola packing claim used in §5. -/

open TraceDirections
open TraceDirections.SharpExamples

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [Finite k] [Finite E]
open scoped BigOperators

example (h : (2 : E) ≠ 0) (j : ℕ) (hj : j < Module.finrank k E) :
    ∃ (A : Set (E × E)) (W : Submodule k (E × E)),
      Sidon A ∧ A ⊆ W ∧ Module.finrank k W = j + Module.finrank k E ∧
      Nat.card A = Nat.card k ^ j ∧
      ∀ ⦃p q⦄, p ∈ A → q ∈ A → p.1 ≠ q.1 →
        Algebra.trace k E (slope p q) = 0 :=
  trace_zero_sharp h j hj

example (h : (2 : E) ≠ 0) (r : ℕ) [NeZero r] (hm : Module.finrank k E = 2*r) :
    ∃ (A : Set (E × E)) (W : Submodule k (E × E)) (c : E),
      c ≠ 0 ∧ Sidon A ∧ A ⊆ W ∧ Module.finrank k W = Module.finrank k E ∧
      Nat.card A = Nat.card k ^ r ∧
      ∀ ⦃p q⦄, p ∈ A → q ∈ A → p.1 ≠ q.1 →
        Algebra.trace k E (c * slope p q) = 0 :=
  half_subfield_sharp h r hm

example {I : Type*} [Fintype E] [Fintype I] (b : I → E × E) (s : I → Bool)
    (U : I → Finset E) (hd : Pairwise (fun i j =>
      Disjoint (nonzeroDifferences (signedLayer (b i) (s i) ↑(U i)))
        (nonzeroDifferences (signedLayer (b j) (s j) ↑(U j))))) :
    (∑ i, (U i).card)^2 ≤ Fintype.card E * ((∑ i, (U i).card) + Fintype.card I ^ 2) :=
  signed_layer_packing b s U hd
