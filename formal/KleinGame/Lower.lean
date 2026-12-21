import KleinGame.Restriction
import KleinGame.Relations
import KleinGame.Split

/-!
# The sharp local dimension bound for the Klein game

A family of vectors may include a reference system. The local rank is
the dimension of the span of all slices. Every subspace of that span
preserved by the site's involutions has dimension divisible by four.
In particular this applies to the full local span itself.
-/

noncomputable section
namespace KleinGame.Lower

open Module

variable {X : Q → Type} {R : Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (A : (j : Q) → Q → Mat (X j)) (Ψ : R → Labels X → ℂ)
  (hA : ∀ j s, A j s * A j s = 1) (h : ∀ r, Wins A (Ψ r)) (i : Q)

include hA h

theorem stable_dimension (S : Submodule ℂ (X i → ℂ))
    (st : Stable A i S) (hs : S ≤ localSpan Ψ i) :
    4 ∣ finrank ℂ S := by
  let F := letter A i S st
  have hf : ∀ s, F s * F s = 1 := letter_square A hA i S st
  have hc {s : Q} {w : List (Fin 8)}
      (hw : Isolates w false (comm core (basic s))) :
      Commute (read F core) (read F (basic s)) := by
    apply commutes F hf
    have he := scalar_word A Ψ hA h i S st hs hw
    simpa only [sign, Bool.false_eq_true, if_false, one_smul] using he
  have hd : read F core * read F core = -1 := by
    rw [← read_append]
    have he := scalar_word A Ψ hA h i S st hs square_word
    refine he.trans ?_
    apply LinearMap.ext
    intro x
    change (-1 : ℂ) • x = -x
    exact neg_one_smul ℂ x
  exact central_dimension (read F (basic 1)) (read F (basic 2)) (read F core)
    (read_injective F hf _) (read_injective F hf _) (hc first_word) (hc second_word)
    (twisted_pair F hf _ _) hd

theorem rank : 4 ∣ finrank ℂ (localSpan Ψ i) :=
  stable_dimension A Ψ hA h i _ (invariant i A Ψ hA h) le_rfl

theorem minimum (hn : ∃ r, Ψ r ≠ 0) : 4 ≤ Fintype.card (X i) := by
  obtain ⟨r,hr⟩ := hn
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hr
  have hv : slice (Ψ r) i y ≠ 0 := by
    intro hz
    apply hy
    simpa [slice] using congrFun hz (y i)
  letI : Nontrivial (localSpan Ψ i) :=
    ⟨⟨⟨_,slice_mem Ψ i r y⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
  have hp : 0 < finrank ℂ (localSpan Ψ i) := Module.finrank_pos
  have hb := (localSpan Ψ i).finrank_le
  rw [Module.finrank_pi] at hb
  exact (Nat.le_of_dvd hp (rank A Ψ hA h i)).trans hb

end KleinGame.Lower
