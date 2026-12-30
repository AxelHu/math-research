module

public import OrderedPhases.Counts

@[expose] public section

/-!
# Ordered lifting on arbitrary subfamilies

Answer types may depend on the column. We express balancing
and signed counts by testing against arbitrary integer functions.
Even with no columns, the vector must have total mass zero, since
words are lists of positive-negative pairs.
-/

namespace OrderedPhases.Squarefree

variable {I X : Type*} {D : I → Type*} [Fintype X]

def Balanced (L : ∀ i, X → D i) (s : Finset I) (z : X → ℤ) : Prop :=
  ∀ i ∈ s, ∀ f : D i → ℤ, eval (fun x => f (L i x)) z = 0

def TrivialAt (L : ∀ i, X → D i) (s : Finset I) (w : Word X) : Prop :=
  ∀ i ∈ s, readWord (fun x => FreeGroup.of (L i x)) w = 1

def Realizes (w : Word X) (z : X → ℤ) : Prop :=
  ∀ f : X → ℤ, signed f w = eval f z

def words (L : ∀ i, X → D i) (s : Finset I) : AddSubgroup (X → ℤ) where
  carrier := {z | ∃ w, TrivialAt L s w ∧ Realizes w z}
  zero_mem' := ⟨[], fun _ _ => rfl, fun f => by simp [signed]⟩
  add_mem' := by
    rintro z u ⟨v, hv, hz⟩ ⟨w, hw, hu⟩
    exact ⟨v ++ w, fun i hi => by rw [readWord_append, hv i hi, hw i hi, one_mul],
      fun f => by rw [signed_append, hz f, hu f, map_add]⟩
  neg_mem' := by
    rintro z ⟨w, hw, hz⟩
    exact ⟨opposite w, fun i hi => by rw [readWord_opposite, hw i hi, inv_one],
      fun f => by rw [signed_opposite, hz f, map_neg]⟩

def CompleteTable (L : ∀ i, X → D i) : Prop :=
  ∀ (s : Finset I) (z : X → ℤ), (∑ x, z x) = 0 → Balanced L s z → z ∈ words L s

lemma eval_int (f z : X → ℤ) : eval f z = ∑ x, z x * f x := by simp [eval_apply]

lemma Realizes.count_eq [DecidableEq X] {w : Word X} {z : X → ℤ} (h : Realizes w z) :
    count w = z := by
  funext x
  have he := h (fun y => if y = x then 1 else 0)
  rw [← eval_count] at he
  simpa [eval_int] using he

lemma realizes_count [DecidableEq X] (w : Word X) : Realizes w (count w) :=
  fun f => (eval_count f w).symm

lemma arbitrary_word [Nonempty X] (z : X → ℤ) (h : (∑ x, z x) = 0) :
    ∃ w, Realizes w z := by
  classical
  obtain ⟨w, hw, _⟩ := reference_word (Classical.arbitrary X) z h
  exact ⟨w, hw ▸ realizes_count w⟩

omit [Fintype X] in
lemma TrivialAt.read {L : ∀ i, X → D i} {s : Finset I} {w : Word X}
    (h : TrivialAt L s w) (i : I) (hi : i ∈ s) {M : Type*} [Group M] (f : D i → M) :
    readWord (fun x => f (L i x)) w = 1 := by
  have he := congrArg (FreeGroup.lift f) (h i hi)
  simpa only [map_readWord, FreeGroup.lift_apply_of, map_one] using he

lemma Balanced.fiber {L : ∀ i, X → D i} {s : Finset I} {z : X → ℤ}
    (h : Balanced L s z) {i : I} (hi : i ∈ s) [DecidableEq (D i)] (y : D i) :
    (∑ x, if L i x = y then z x else 0) = 0 := by
  simpa [eval_int] using h i hi (fun a => if a = y then 1 else 0)

lemma balanced_of_fibers {L : ∀ i, X → D i} {s : Finset I} {z : X → ℤ}
    [∀ i, DecidableEq (D i)]
    (h : ∀ i ∈ s, ∀ y, (∑ x, if L i x = y then z x else 0) = 0) :
    Balanced L s z := by
  classical
  intro i hi f
  have he : (∑ y ∈ Finset.univ.image (L i),
      (∑ x, if L i x = y then z x else 0) * f y) = 0 := by simp [h i hi]
  simp only [Finset.sum_mul, ite_mul, zero_mul] at he
  rw [Finset.sum_comm] at he
  simpa [eval_int, Finset.mem_image_of_mem (L i) (Finset.mem_univ _)] using he

lemma CompleteTable.lifts {Q : Type*} [DecidableEq X] [DecidableEq Q]
    [Fintype I] [Nonempty I] {L : I → X → Q} (h : CompleteTable L) : Lifts L := by
  intro z hz
  have hb : Balanced L Finset.univ z := balanced_of_fibers
    (fun i _ => (mem_relations _ _).mp hz i)
  have ht : ∑ x, z x = 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa [eval_int] using hb i (Finset.mem_univ _) (fun _ => 1)
  obtain ⟨w, hw, hc⟩ := h _ _ ht hb
  exact ⟨w, fun i => hw i (Finset.mem_univ _), hc.count_eq⟩

end OrderedPhases.Squarefree
