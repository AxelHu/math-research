module

public import FourAlgebra.Pairing
public import FourAlgebra.Transport

@[expose] public section

/-!
# The mixed-order obstruction

The random matrix count is factored out as an explicit hypothesis. Its
output consists of three binary matrices. Their integer lifts and the
associated operator on the finite group are constructed below.
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

theorem encode_framed (A B C : Bin n) : Framed (encode A B C) := by
  intro j _
  simp [encode, binary_one]

/-- Direct input for the obstruction after choosing the three matrices.
The reverse transport V can be any integral lift, in particular the
adjoint of the upper transport. -/
theorem operator_obstruction {H : Mat n} {A B C : Bin n}
    (hh : HardTriple (binary H) A B C) (V : Site → Site → Mat n) :
    ∃ g : Operator n, Represents (model (encode A B C) V) g ∧
      ∀ f : Operator n, StarEquation H f →
        ∀ t : ℕ, 6*t ≤ n/32 → 2^t < Nat.card (Set.range (f.comp g - g.comp f)) := by
  have hm := model_shape (encode A B C) V
  obtain ⟨g, hg⟩ := hm.compatible.realize
  refine ⟨g, hg, fun f hs t ht => ?_⟩
  obtain ⟨T, hf⟩ := exists_lift f
  apply lt_of_not_ge
  apply obstruct hf hg (hs.diagonal hf) hm (encode_framed A B C) _ ht
  simpa [encode, binary_liftBin] using hh

/-- Given the binary counting result, the obstruction holds at every
positive multiple of 1024. The parameter t = 2*k leaves room for a
factor two when passing from two decompositions to one commutator. -/
theorem size_1024 {k : ℕ} {H : Mat (1024*k)}
    (hh : ∃ A B C : Bin (1024*k), HardTriple (binary H) A B C)
    (adj : Mat (1024*k) → Mat (1024*k)) :
    ∃ (U : Site → Site → Mat (1024*k)) (g : Operator (1024*k)),
      Represents (model U (fun i j => adj (U i j))) g ∧
      ∀ f : Operator (1024*k), StarEquation H f →
        2^(2*k) < Nat.card (Set.range (f.comp g - g.comp f)) := by
  obtain ⟨A,B,C,h⟩ := hh
  obtain ⟨g,hg,hf⟩ := operator_obstruction h (fun i j => adj (encode A B C i j))
  exact ⟨encode A B C, g, hg, fun f hs => hf f hs (2*k) (by omega)⟩

end FourAlgebra
