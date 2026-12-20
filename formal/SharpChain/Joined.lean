import SharpChain.Witness
import Mathlib.Order.Sublattice
import Mathlib.Data.Finite.Prod

/-! The ordinal sum identifying the top of the lower lattice and the
bottom of the upper lattice is a sublattice of their product. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable (α β : Type) [Lattice α] [OrderTop α]
    [Lattice β] [OrderBot β]

def joined : Sublattice (α × β) where
  carrier := {z | z.2 = ⊥ ∨ z.1 = ⊤}
  supClosed' := by
    intro a ha b hb
    change a.2 ⊔ b.2 = ⊥ ∨ a.1 ⊔ b.1 = ⊤
    rcases ha with h|h
    · rcases hb with k|k
      · left
        rw [h,k,sup_idem]
      right
      rw [k,sup_top_eq]
    right
    rw [h,top_sup_eq]
  infClosed' := by
    intro a ha b hb
    change a.2 ⊓ b.2 = ⊥ ∨ a.1 ⊓ b.1 = ⊤
    rcases ha with h|h
    · left
      rw [h,bot_inf_eq]
    rcases hb with k|k
    · left
      rw [k,inf_bot_eq]
    right
    rw [h,k,inf_idem]

namespace joined

instance [OrderBot α] : OrderBot (joined α β) where
  bot := ⟨(⊥,⊥),Or.inl rfl⟩
  bot_le _ := ⟨bot_le,bot_le⟩

instance [OrderTop β] : OrderTop (joined α β) where
  top := ⟨(⊤,⊤),Or.inr rfl⟩
  le_top _ := ⟨le_top,le_top⟩

def left : α ↪o joined α β where
  toFun a := ⟨(a,⊥),Or.inl rfl⟩
  inj' := fun _ _ h => congrArg (fun x : joined α β => x.val.1) h
  map_rel_iff' := ⟨fun h => h.1,fun h => ⟨h,le_rfl⟩⟩

def right : β ↪o joined α β where
  toFun b := ⟨(⊤,b),Or.inr rfl⟩
  inj' := fun _ _ h => congrArg (fun x : joined α β => x.val.2) h
  map_rel_iff' := ⟨fun h => h.2,fun h => ⟨le_rfl,h⟩⟩

variable {α β}

theorem left_le_right (a : α) (b : β) : left α β a ≤ right α β b := ⟨le_top,bot_le⟩

def rank (r : α → ℕ) (u : β → ℕ) (x : joined α β) : ℕ :=
  r x.val.1 + u x.val.2

theorem strict {r : α → ℕ} {u : β → ℕ} (hr : StrictMono r) (hu : StrictMono u) :
    StrictMono (rank r u) := by
  intro a b h
  have ha : a.val.1 ≤ b.val.1 := h.le.1
  have hb : a.val.2 ≤ b.val.2 := h.le.2
  rcases ha.eq_or_lt with h1|h1
  · have h2 := lt_of_le_of_ne hb (fun e => h.ne (Subtype.ext (Prod.ext h1 e)))
    exact Nat.add_lt_add_of_le_of_lt (hr.monotone ha) (hu h2)
  exact Nat.add_lt_add_of_lt_of_le (hr h1) (hu.monotone hb)

def weight (w : α → ℝ) (v : β → ℝ) (x : joined α β) : ℝ :=
  if x.val.2 = ⊥ then w x.val.1 else v x.val.2

theorem weight_left (w : α → ℝ) (v : β → ℝ) (a : α) :
    weight w v (left α β a) = w a := if_pos rfl

theorem weight_right (w : α → ℝ) (v : β → ℝ) {b : β} (hb : b ≠ ⊥) :
    weight w v (right α β b) = v b := if_neg hb

end joined
end SharpChain.Profile
