import CayleyGame.Signs
import CayleyGame.Balance
import Mathlib.Algebra.Module.Defs

/-!
# Obstruction to a perfect Pauli strategy

The argument uses only the algebraic laws of the observables. They
can act on any module where the candidate winning vector differs
from its negative. Neither a matrix representation nor a limit on
the number of qubits is required.
-/

namespace CayleyGame

section Products

variable {J X Q M : Type*} [Monoid M]

def clause (L : J → X → Q) (A : J → Q → M) (order : List J) (x : X) : M :=
  (order.map fun j => A j (L j x)).prod

private lemma split_prod (f g : X → M) (h : ∀ x y, Commute (g x) (f y)) (w : List X) :
    (w.map (fun x => f x * g x)).prod = (w.map f).prod * (w.map g).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hc : Commute (g x) (w.map f).prod := by
      apply Commute.list_prod_right
      intro v hv
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
      exact h x y
    rw [mul_assoc, ← mul_assoc (g x), hc.eq, mul_assoc, mul_assoc]

theorem word_identity (L : J → X → Q) (A : J → Q → M)
    (cross : ∀ i j, i ≠ j → ∀ s t, Commute (A i s) (A j t))
    (order : List J) (ho : order.Nodup)
    (w : List X) (hw : ∀ j, ((w.map (L j)).map (A j)).prod = 1) :
    (w.map (clause L A order)).prod = 1 := by
  induction order with
  | nil =>
    clear hw ho
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.map_cons, List.prod_cons, ih, mul_one]; rfl
  | cons i js ih =>
    obtain ⟨hi, hj⟩ := List.nodup_cons.mp ho
    let f := fun x => A i (L i x)
    have hc : ∀ x y, Commute (clause L A js x) (f y) := by
      intro x y
      apply Commute.list_prod_left
      intro v hv
      obtain ⟨j, h, rfl⟩ := List.mem_map.mp hv
      exact cross j i (fun hji => hi (hji ▸ h)) _ _
    have hf : (w.map f).prod = 1 := by
      simpa only [List.map_map, Function.comp_def] using hw i
    have he : clause L A (i :: js) = fun x => f x * clause L A js x := by
      funext x
      simp only [clause, List.map_cons, List.prod_cons, f]
    rw [he, split_prod _ _ hc, hf, ih hj, one_mul]

end Products

open Row

variable {H M V : Type*} [Group H] [Fintype H] [DecidableEq H]
    [Ring M] [AddCommGroup V] [Module M V]

/-- Passing the mixed test modulo two with an odd incidence multiple. -/
def BinaryPass (H : Type*) [Group H] [Fintype H] [DecidableEq H] : Prop :=
  ∃ (w : List (Row H)) (k : ℤ), Odd k ∧ Even w.length ∧ Counts w k ∧
    ∀ a t u, t ≠ u → Even (mixed (delta t) (delta u) (w.map (question a)))

structure PauliLaws (A : H → H → M) (v : V) : Prop where
  invol : ∀ a s, A a s * A a s = 1
  cross : ∀ a b, a ≠ b → ∀ s t, Commute (A a s) (A b t)
  localSigns : ∀ a s t, A a s * A a t = A a t * A a s ∨ A a s * A a t = -(A a t * A a s)
  nonzero : v ≠ -v
  win : ∀ x, clause question A Finset.univ.toList x • v = if x = O 1 then -v else v

private lemma PauliLaws.action {A : H → H → M} {v : V} (h : PauliLaws A v)
    (w : List (Row H)) :
    (w.map (clause question A Finset.univ.toList)).prod • v =
      ((-1 : M) ^ w.count (O 1)) • v := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ih]
    rcases Nat.even_or_odd (w.count (O 1)) with he | ho
    · by_cases hx : x = O 1
      · rw [hx, List.count_cons_self, pow_succ, he.neg_one_pow]
        simp [h.win]
      · rw [List.count_cons_of_ne hx, he.neg_one_pow]
        simp [h.win, hx]
    · by_cases hx : x = O 1
      · rw [hx, List.count_cons_self, pow_succ, ho.neg_one_pow]
        simp [h.win]
      · rw [List.count_cons_of_ne hx, ho.neg_one_pow]
        simp [h.win, hx]

omit [Fintype H] in
lemma Counts.first {w : List (Row H)} {k : ℤ} (h : Counts w k) : FirstOrder w := by
  intro a t
  rw [alternating_map, split_question (inv_mul_cancel_right t a), alternating_add,
    h.1, h.2, add_neg_cancel]

omit [Fintype H] in
lemma Counts.odd {w : List (Row H)} {k : ℤ} (h : Counts w k) (hk : Odd k) :
    Odd (w.count (O 1)) := by
  have hp : Even ((w.count (O 1) : ℤ) - alternating (delta (O 1)) w) := parity _ _
  rw [h.2] at hp
  obtain ⟨a, ha⟩ := hp
  rw [Int.odd_iff] at hk
  exact Nat.odd_iff.mpr (by omega)

theorem no_pauli (h : BinaryPass H) (A : H → H → M) (v : V) : ¬ PauliLaws A v := by
  intro hv
  obtain ⟨w, k, hk, _, hc, hm⟩ := h
  have hloc (a : H) : ((w.map (question a)).map (A a)).prod = 1 :=
    Signs.sort _ (hv.invol a) (hv.localSigns a) _ (hc.first a) (hm a)
  have he := hv.action w
  rw [word_identity _ _ hv.cross _ (Finset.nodup_toList _) w hloc, one_smul,
    (hc.odd hk).neg_one_pow, neg_one_smul] at he
  exact hv.nonzero he

end CayleyGame
