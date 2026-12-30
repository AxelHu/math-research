module

public import OrderedSquarefree.Pullback

@[expose] public section

/-! # Lifting a relation separately in each slice -/

namespace OrderedPhases.Squarefree

variable {I X B : Type*} {D E : I → Type*}

def paired (L : ∀ i, X → D i) (R : ∀ i, B → E i) (i : I) (x : X × B) : D i × E i :=
  (L i x.1, R i x.2)

variable [Fintype X] [Fintype B]

def Sliced (L : ∀ i, X → D i) (s : Finset I) (z : X × B → ℤ) : Prop :=
  ∀ b : B, Balanced L s (fun x => z (x,b))

lemma by_slices [Nonempty X] [Nonempty B] {L : ∀ i, X → D i} (hl : CompleteTable L)
    (R : ∀ i, B → E i) {s : Finset I} {z : X × B → ℤ} (ht : (∑ x, z x) = 0)
    (hs : Sliced L s z) : z ∈ words (paired L R) s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · obtain ⟨w, hw⟩ := arbitrary_word z ht
    exact ⟨w, fun _ h => (Finset.notMem_empty _ h).elim, hw⟩
  let part (b : B) (x : X × B) := if b = x.2 then z x else 0
  have hz : ∑ b, part b = z := by
    ext x
    simp [part]
  rw [← hz]
  apply AddSubgroup.sum_mem
  intro b _
  have h0 : (∑ x, z (x,b)) = 0 := by
    simpa [eval_int] using hs b i hi (fun _ => 1)
  obtain ⟨w, hw, hc⟩ := hl s _ h0 (hs b)
  refine ⟨send (fun x => (x,b)) w, ?_, ?_⟩
  · intro j hj
    rw [send_read]
    exact hw.read j hj (fun y => FreeGroup.of (y, R j b))
  intro f
  rw [send_signed, hc, eval_int, eval_int, Fintype.sum_prod_type]
  simp [part, ite_mul]

end OrderedPhases.Squarefree
