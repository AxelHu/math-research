import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-! The seven-row calculation from Section 5.  The predicate P means
occurrence under some numbering of the internal vertices. -/

namespace PenultimateEven.Seven

abbrev V := Fin 7
abbrev State := V → V → Bool

def edges (r : V) : List Nat :=
  match r.val with
  | 0 => [1,2,3,4,5,6,12,13,23,45,46,56]
  | 1 => [1,2,3,4,5,12,13,16,23,45,46,56]
  | 2 => [1,2,3,4,13,15,16,24,25,26,35,46]
  | 3 => [1,2,3,4,13,14,15,23,25,26,46,56]
  | 4 => [1,2,3,4,13,15,16,24,25,26,34,56]
  | 5 => [1,2,3,4,5,12,13,16,24,36,45,56]
  | _ => [1,2,3,4,5,12,13,14,25,36,46,56]

def graph (r : V) : State := fun i j =>
  (edges r).contains (10 * min i.val j.val + max i.val j.val)

def degree (G : State) (i : V) : Nat :=
  (Finset.univ.filter fun j => G i j = true).card

def edge (i j a b : V) : Bool :=
  (i == a && j == b) || (i == b && j == a)

def exchange (G : State) (i j k : V) : State := fun a b =>
  edge a b i j || (G a b && !(edge a b i k))

def move (r : V) : V × V :=
  match r.val with
  | 0 => (1,4)
  | 1 => (2,4)
  | 2 => (5,6)
  | 3 | 4 => (5,0)
  | _ => (6,0)

def witness (r k : V) : V × List V :=
  match r.val, k.val with
  | 0,0 => (1,[0,4,5,6,2,3,1])
  | 1,0 => (2,[0,1,4,3,5,2,6])
  | 1,1 => (5,[0,4,2,5,3,1,6])
  | 2,1 => (3,[2,6,0,4,5,1,3])
  | 2,2 => (4,[1,0,6,3,5,2,4])
  | 3,1 => (5,[0,2,3,5,1,4,6])
  | 3,2 => (6,[0,1,3,4,5,2,6])
  | 4,1 => (5,[0,2,4,5,3,1,6])
  | 4,2 => (5,[0,1,3,5,4,2,6])
  | _,_ => (0,[])

def relabel (r k x : V) : V := (witness r k).2[x.val]?.getD 0

def check (r : V) : Prop :=
  let i := (move r).1
  let j := (move r).2
  degree (graph r) i = 3 ∧ i ≠ j ∧ graph r i j = false ∧
    ∀ k : V, graph r i k = true →
      let Y := exchange (graph r) i j k
      let s := (witness r k).1
      let f := relabel r k
      (∃ u, degree Y u < 3) ∨
        (degree Y 0 = 6 ∧ Y 1 2 = true ∧ Y 1 3 = true ∧ Y 2 3 = false) ∨
        (r.val < s.val ∧ (∀ u v, f u = f v → u = v) ∧ (∀ v, ∃ u, f u = v) ∧
          ∀ u v, Y (f u) (f v) = graph s u v)

instance (r : V) : Decidable (check r) := by
  unfold check
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checked : ∀ r : V, check r := by decide +kernel

structure Projected (P : State → Prop) : Prop where
  lower : ∀ {G}, P G → ∀ i, 3 ≤ degree G i
  swap : ∀ {G i j}, P G → degree G i = 3 → i ≠ j → G i j = false →
    ∃ k, G i k = true ∧ P (exchange G i j k)
  triangle : ∀ {G}, P G → degree G 0 = 6 → G 1 2 = true → G 1 3 = true → G 2 3 = true
  numbering : ∀ {G}, P G → ∀ f : V ≃ V, P (fun i j => G (f i) (f j))

variable {P : State → Prop}

theorem advance (R : Projected P) {r : V} (h : P (graph r)) :
    ∃ s : V, r.val < s.val ∧ P (graph s) := by
  obtain ⟨hd, hn, hm, branch⟩ := checked r
  obtain ⟨k, hk, hy⟩ := R.swap h hd hn hm
  rcases branch k hk with ⟨u, hu⟩ | ⟨h0, h2, h3, h4⟩ | ⟨larger, inj, sur, eq⟩
  · exact (not_lt_of_ge (R.lower hy u) hu).elim
  · have he := R.triangle hy h0 h2 h3
    exact (Bool.noConfusion (he.symm.trans h4))
  let π := Equiv.ofBijective (relabel r k) ⟨inj, sur⟩
  refine ⟨(witness r k).1, larger, ?_⟩
  have hy' := R.numbering hy π
  have ht : (fun i j => exchange (graph r) (move r).1 (move r).2 k (π i) (π j)) =
      graph (witness r k).1 := funext fun i => funext (eq i)
  rw [ht] at hy'
  exact hy'

theorem exclude (R : Projected P) (r : V) : ¬P (graph r) := by
  have down (n : Nat) : ∀ s : V, 7 ≤ n + s.val → ¬P (graph s) := by
    induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs hp
      obtain ⟨t, ht, h⟩ := advance R hp
      exact ih t (by omega) h
  exact down 7 r (by omega)

theorem no_two_triangles (R : Projected P) : ¬P (graph 0) := exclude R 0

end PenultimateEven.Seven
