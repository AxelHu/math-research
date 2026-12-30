module
public import PriceChain.Defect

@[expose] public section

/-!
# Detecting a missing length by adding a direct summand

If the previous form is alternating on the radical of the current
form, its diagonal on characteristic vectors is a single scalar.
This scalar is additive on orthogonal sums. We use witnesses for
its failure to be single-valued, so no quotient representatives or
determinants over power series are needed.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E T X Y : Type*} [Field K] [CharP K 2]
    [AddCommGroup E] [Module K E] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {A : Series K E} {B : Series K T} {U : Series K X} {V : Series K Y}
    {j : ℕ} {x : E} {y : T}

lemma invariant (hs : (A j).IsSymm) (hn : ¬ Witness A j)
    {x z : E} (hx : Represents (A (j+1)) x) (hz : Represents (A (j+1)) z) :
    A j x x = A j z z := by
  rw [← CharTwo.add_eq_zero, ← diag_add hs]
  exact by_contra fun h => hn ⟨x + z,hx.agree hz,h⟩

lemma Represents.of_equiv (h : Equivalent (join A U) (join B V))
    {u : X} (hx : Represents (A (j+1)) x) (hu : Represents (U (j+1)) u) :
    ∃ z : T, ∃ v : Y, Represents (B (j+1)) z ∧ Represents (V (j+1)) v ∧
      B j z z + V j v v = A j x x + U j u u := by
  obtain ⟨e,he⟩ := h
  have hrep : Represents (join B V (j+1)) (e (x,u)) := by
    intro t
    obtain ⟨w,rfl⟩ := e.surjective t
    rw [he,he]
    exact (hx.add hu) w
  refine ⟨(e (x,u)).1,(e (x,u)).2,?_,?_,he j (x,u) (x,u)⟩
  · intro z
    simpa [join] using hrep (z,0)
  · intro v
    simpa [join] using hrep (0,v)

variable [Finite K] [FiniteDimensional K X]

/-- If adding the same summand changes the scalar invariant, the
summand necessarily has a witness of this length. -/
theorem force_witness (hs : (U j).IsSymm) (ht : (U (j+1)).IsSymm)
    (h : Equivalent (join A U) (join B U)) (hx : Represents (A (j+1)) x)
    (hy : ∀ z, Represents (B (j+1)) z → B j z z ≠ A j x x) :
    Witness U j := by
  obtain ⟨u,hu⟩ := exists_rep ht
  obtain ⟨z,v,hz,hv,he⟩ := Represents.of_equiv h hx hu
  by_contra hn
  rw [invariant hs hn hv hu] at he
  exact hy z hz (add_right_cancel he)

theorem force_nonzero (ht : (U (j+1)).IsSymm)
    (h : Equivalent (join A U) (join B V)) (hx : Represents (A (j+1)) x)
    (hy : ∀ z, Represents (B (j+1)) z → B j z z ≠ A j x x) :
    (∃ w, U j w w ≠ 0) ∨ (∃ w, V j w w ≠ 0) := by
  obtain ⟨u,hu⟩ := exists_rep ht
  obtain ⟨z,v,hz,hv,he⟩ := Represents.of_equiv h hx hu
  by_contra! hn
  rw [hn.1 u,hn.2 v] at he
  exact hy z hz (add_right_cancel he)

end
end PhasePrices.Chain
