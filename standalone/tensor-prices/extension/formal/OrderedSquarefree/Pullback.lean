module

public import OrderedSquarefree.Tables

@[expose] public section

/-!
# Pullback through a surjection of row sets

The row map need only identify the same pairs in each column.
The correction for duplicate rows uses a zero-sum reference word
and its image under a section followed by the opposite operation.
-/

namespace OrderedPhases.Squarefree

open Function

variable {I X Y D E : Type*}

def send (t : X → Y) (w : Word X) : Word Y := w.map (Prod.map t t)

lemma send_read {M : Type*} [Group M] (f : Y → M) (t : X → Y) (w : Word X) :
    readWord f (send t w) = readWord (fun x => f (t x)) w := by
  simp [send, readWord, List.map_map, comp_def]

lemma send_signed (f : Y → ℤ) (t : X → Y) (w : Word X) :
    signed f (send t w) = signed (fun x => f (t x)) w := by
  simp [send, signed, List.map_map, comp_def]

lemma factor [Nonempty E] (p : X → D) (q : X → E)
    (h : ∀ x y, p x = p y → q x = q y) : ∃ u : D → E, ∀ x, u (p x) = q x := by
  classical
  have aux (d : D) : ∃ e, ∀ x, p x = d → e = q x := by
    by_cases he : ∃ x, p x = d
    · obtain ⟨x, rfl⟩ := he
      exact ⟨q x, fun y hy => h x y hy.symm⟩
    exact ⟨Classical.arbitrary E, fun x hx => (he ⟨x, hx⟩).elim⟩
  choose u hu using aux
  exact ⟨u, fun x => hu _ x rfl⟩

variable [Fintype X] [Fintype Y] [Nonempty X] {A B : I → Type*}

lemma CompleteTable.pullback {L : ∀ i, X → A i} {R : ∀ i, Y → B i}
    (h : CompleteTable R) (t : X → Y) (ht : Surjective t)
    (he : ∀ i x y, L i x = L i y ↔ R i (t x) = R i (t y)) : CompleteTable L := by
  classical
  intro s z hz hb
  obtain ⟨u, hu⟩ := ht.hasRightInverse
  obtain ⟨v, hv⟩ := arbitrary_word z hz
  let a := count (send t v)
  have ha : Balanced R s a := by
    intro i hi f
    obtain ⟨g, hg⟩ := factor (L i) (fun x => f (R i (t x)))
      (fun x y eq => congrArg f ((he i x y).mp eq))
    change eval _ (count (send t v)) = 0
    rw [eval_count, send_signed, hv]
    have hq : (fun x => f (R i (t x))) = fun x => g (L i x) := (funext hg).symm
    rw [hq]
    exact hb i hi g
  obtain ⟨w, hw, hc⟩ := h s a (count_total _) ha
  refine ⟨v ++ opposite (send u (send t v)) ++ send u w, ?_, ?_⟩
  · intro i hi
    let : Nonempty (A i) := ⟨L i (Classical.arbitrary X)⟩
    have hs (y y' : Y) (e : R i y = R i y') : L i (u y) = L i (u y') :=
      (he _ _ _).mpr (by rw [hu y, hu y', e])
    obtain ⟨g, hg⟩ := factor (R i) (fun y => L i (u y)) hs
    have hw' : readWord (fun y => FreeGroup.of (L i (u y))) w = 1 := by
      simpa only [hg] using hw.read i hi (fun d => FreeGroup.of (g d))
    have he' : (fun x => FreeGroup.of (L i (u (t x)))) = fun x => FreeGroup.of (L i x) :=
      funext fun x => congrArg FreeGroup.of ((he i _ _).mpr (by rw [hu]))
    rw [readWord_append, readWord_append, readWord_opposite, send_read, send_read,
      send_read, he', hw', mul_inv_cancel, mul_one]
  intro f
  rw [signed_append, signed_append, signed_opposite, send_signed f u, send_signed f u, hv, hc]
  unfold a
  rw [eval_count, add_assoc, neg_add_cancel, add_zero]

end OrderedPhases.Squarefree
