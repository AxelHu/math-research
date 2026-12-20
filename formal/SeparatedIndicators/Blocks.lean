import SeparatedIndicators.Slope

/-!
An arbitrary consecutive block can be moved to its last label.
Testing all adjacent pairs suffices. Every longer block gives strict loss.
-/

noncomputable section
namespace SeparatedIndicators

def lastBlock (a : Layer) : List Layer → Layer
  | [] => a
  | b::xs => merge a (lastBlock b xs)

def separated (q : ℝ) (a : Layer) : List Layer → Prop
  | [] => True
  | b::xs => safe q a b ∧ separated q b xs

def natural (q : ℝ) (a : Layer) : List Layer → ℝ
  | [] => price q a
  | b::xs => price q a + natural q b xs

variable {q : ℝ} {a b c : Layer} {xs : List Layer}

theorem lastBlock_cost (hq : 1 < q) (hs : separated q a (b::xs)) :
    (lastBlock a (b::xs)).h < a.h ∧
    charge (lastBlock a (b::xs)) < charge a ∧
    price q (lastBlock a (b::xs)) ≤ natural q a (b::xs) ∧
    (xs ≠ [] → price q (lastBlock a (b::xs)) < natural q a (b::xs)) := by
  induction xs generalizing a b with
  | nil =>
    rw [separated] at hs
    exact ⟨safe_height (b := b) hq hs.1,safe_charge hq hs.1,hs.1,fun hn => (hn rfl).elim⟩
  | cons c xs ih =>
    rw [separated] at hs
    obtain ⟨hh,hc,hp,_⟩ := ih hs.2
    have ht := (strict_after hq a hc hh).trans_le
      (sub_le_iff_le_add.mpr hs.1)
    have hu : safe q a (lastBlock b (c::xs)) := sub_le_iff_le_add.mp ht.le
    have hl : price q (merge a (lastBlock b (c::xs))) <
        price q a + natural q b (c::xs) := by
      linarith only [ht,hp]
    exact ⟨safe_height (b := lastBlock b (c::xs)) hq hu,safe_charge hq hu,hl.le,fun _ => hl⟩

theorem block_le (hq : 1 < q) (hs : separated q a xs) :
    price q (lastBlock a xs) ≤ natural q a xs := by
  cases xs with
  | nil => exact le_rfl
  | cons b xs => exact (lastBlock_cost hq hs).2.2.1

theorem block_strict (hq : 1 < q) (hs : separated q a (b::c::xs)) :
    price q (lastBlock a (b::c::xs)) < natural q a (b::c::xs) :=
  (lastBlock_cost hq hs).2.2.2 (List.cons_ne_nil _ _)

theorem charge_tail (hq : 1 < q) (hs : separated q a (b::xs)) :
    charge (lastBlock b xs) < charge a :=
  (charge_lt a _).trans (lastBlock_cost hq hs).2.1

end SeparatedIndicators
