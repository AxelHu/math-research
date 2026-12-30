module
public import CommutingLifts.GraphicCutsHeight

/-!
# All ranks: directed compression as a bijection, with the centred case
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

local instance slots (n : ℕ) : Fintype (Labels n) := allLabels n
local instance inhabitedSlots (n : ℕ) : Nonempty (Labels n) := ⟨base n⟩

def Directed : (n : ℕ) → Bounds (Labels n) → Orders n → Prop
  | 0, _, _ => True
  | n+1, d, u => legal (width d) u.1 ∧ Directed n (fold d u.1) u.2

def encode : (n : ℕ) → Bounds (Labels n) → (Labels n → ℤ) → Orders n
  | 0, _, _ => ()
  | n+1, d, x =>
    let k := indexAt d x
    (k, encode n (fold d k) (tailValues x))

def decode : (n : ℕ) → Bounds (Labels n) → Orders n → (Labels n → ℤ)
  | 0, _, _ => fun _ => 0
  | n+1, d, u => raiseAt d u.1 (decode n (fold d u.1) u.2)

def Points (n : ℕ) (d : Bounds (Labels n)) (x : Labels n → ℤ) : Prop :=
  feasible d x ∧ x (base n) = 0

theorem encode_valid (n : ℕ) (d : Bounds (Labels n)) (hd : Tight d)
    (x : Labels n → ℤ) (hx : Points n d x) :
    Directed n d (encode n d x) ∧ decode n d (encode n d x) = x := by
  induction n with
  | zero =>
    refine ⟨True.intro, ?_⟩
    funext i
    cases i
    exact hx.2.symm
  | succ n ih =>
    obtain ⟨g,ht⟩ := encode_step hd hx.1
    obtain ⟨hu,he⟩ := ih _ (hd.fold g) _ ⟨ht,hx.2⟩
    refine ⟨⟨g,hu⟩, ?_⟩
    exact (congrArg (raiseAt d (indexAt d x)) he).trans (unpack hx.1)

theorem decode_valid (n : ℕ) (d : Bounds (Labels n)) (hd : Tight d)
    (u : Orders n) (hu : Directed n d u) :
    Points n d (decode n d u) ∧ encode n d (decode n d u) = u := by
  induction n with
  | zero =>
    refine ⟨⟨?_, rfl⟩, Subsingleton.elim (α := Unit) _ _⟩
    intro i j
    cases i
    cases j
    simp [decode, hd.diag]
  | succ n ih =>
    obtain ⟨g,ht⟩ := hu
    obtain ⟨hx,he⟩ := ih _ (hd.fold g) _ ht
    refine ⟨⟨decode_step hd hx.1, hx.2⟩, ?_⟩
    rw [encode, decode]
    dsimp only
    rw [repack]
    exact Prod.ext rfl he

def compression (n : ℕ) (d : Bounds (Labels n)) (hd : Tight d) :
    {x // Points n d x} ≃ {u // Directed n d u} where
  toFun x := ⟨encode n d x.val, (encode_valid n d hd x.val x.property).1⟩
  invFun u := ⟨decode n d u.val, (decode_valid n d hd u.val u.property).1⟩
  left_inv x := Subtype.ext (encode_valid n d hd x.val x.property).2
  right_inv u := Subtype.ext (decode_valid n d hd u.val u.property).2

theorem centered_iff (n : ℕ) (d : Bounds (Labels n)) (hd : Tight d)
    (c : Labels n → ℤ) (hc : center d c) (u : Orders n) :
    Directed n d u ↔ Accepted n (width d) u := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Directed, Accepted]
    apply and_congr_right
    intro g
    rw [ih _ (hd.fold g) _ (hc.fold _), hc.width_fold hd g]

theorem contained (n : ℕ) (d : Bounds (Labels n)) (hd : Tight d) (u : Orders n)
    (h : Directed n d u) (L : Square (Labels n)) (hl : ∀ i j, width d i j ≤ L i j) :
    Accepted n L u := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨g,ht⟩ := h
    refine ⟨fun i => (g i).trans (hl _ _), ih _ (hd.fold g) _ ht _ ?_⟩
    intro i j
    apply le_trans (width_fold hd g i j).1
    exact min_le_min (hl _ _) (Nat.sub_le_sub_right (Nat.add_le_add (hl _ _) (hl _ _)) _)

/-- Combining the two recursions, every anchored integral height has a
unique normal matrix, and in the centred case every such matrix arises. -/
def Canonical (n : ℕ) (L : Square (Labels n)) (B : Square (Labels n)) : Prop :=
  Normal B L ∧ B (base n) (base n) = 0

theorem Reads.base_zero (n : ℕ) (B : Square (Labels n)) (u : Orders n) (h : Reads n B u) :
    B (base n) (base n) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (rest B) u.2 h.2

theorem height_matrix (n : ℕ) (d : Bounds (Labels n)) (hd : Tight d)
    (x : Labels n → ℤ) (hx : Points n d x) :
    ∃! B, Normal B (width d) ∧ Reads n B (encode n d x) := by
  have hs : Sym (width d) := fun i j => by simp [width, add_comm]
  exact (normal_form n _ _ hs).mp (contained n _ hd _ (encode_valid n _ hd x hx).1 _ (fun _ _ => le_rfl))

theorem matrix_height (n : ℕ) (d : Bounds (Labels n)) (hd : Tight d)
    (c : Labels n → ℤ) (hc : center d c) (B : Square (Labels n)) (b : Canonical n (width d) B) :
    ∃! x, Points n d x ∧ Reads n B (encode n d x) := by
  obtain ⟨u,hu⟩ := read n B b.1.toTree b.2
  have ha := eligible n _ _ _ (fun i j => by simp [width, add_comm]) b.1.toTree b.1.fits hu
  obtain ⟨hx,he⟩ := decode_valid n d hd u ((centered_iff n d hd c hc u).mpr ha)
  refine ⟨decode n d u, ⟨hx, by rw [he]; exact hu⟩, ?_⟩
  rintro x ⟨hp,hr⟩
  have e := reads_once n B _ _ hr hu
  exact (encode_valid n d hd x hp).2.symm.trans (congrArg (decode n d) e)

end GraphicCuts

end
end CommutingLifts
