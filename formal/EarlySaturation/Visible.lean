import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! A counting injection from terminal binary states to visible rows. -/

namespace EarlySaturation

/-- A single visible tag, including the delayed bit. -/
def tag (previous : Bool) (raw : Fin 3) : ℕ × ℕ :=
  let p := previous.toNat
  match raw with
  | 0 => (0, p)
  | 1 => (1, p)
  | 2 => (0, p + 1)

/-- The shared tag (0,1) uses the extra bit to recover the previous state.
Each exclusive tag uses it to distinguish its two preimages. -/
def encode (previous : Bool) (code : Fin 5) : (ℕ × ℕ) × Bool :=
  match code with
  | 0 => ((0, 1), previous)
  | 1 => ((1, previous.toNat), false)
  | 2 => ((1, previous.toNat), true)
  | 3 => ((0, 2 * previous.toNat), false)
  | 4 => ((0, 2 * previous.toNat), true)

theorem encode_legal : ∀ p : Bool, ∀ a : Fin 5,
    ∃ b : Fin 3, tag p b = (encode p a).1 := by
  decide +kernel

theorem encode_unique : ∀ p q : Bool, ∀ a b : Fin 5,
    encode p a = encode q b → p = q ∧ a = b := by
  decide +kernel

/-- No multiplicity assumption on the terminal states is needed. -/
theorem visible_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Bool)) (V : Finset (ι → ℕ × ℕ))
    (contains : ∀ p ∈ S, ∀ raw : ι → Fin 3, (fun i => tag (p i) (raw i)) ∈ V) :
    S.card * 5 ^ Fintype.card ι ≤ V.card * 2 ^ Fintype.card ι := by
  let f : (↥S × (ι → Fin 5)) → (↥V × (ι → Bool)) := fun u =>
    (⟨fun i => (encode (u.1.val i) (u.2 i)).1, by
       obtain ⟨raw, h⟩ := Classical.axiomOfChoice
         (fun i => encode_legal (u.1.val i) (u.2 i))
       rw [← funext h]
       exact contains _ u.1.property raw⟩,
     fun i => (encode (u.1.val i) (u.2 i)).2)
  have inj : Function.Injective f := by
    intro u v eq
    have column (i : ι) : u.1.val i = v.1.val i ∧ u.2 i = v.2 i := by
      apply encode_unique
      exact Prod.ext (congrArg (fun w : ↥V × (ι → Bool) => w.1.val i) eq)
        (congrArg (fun w : ↥V × (ι → Bool) => w.2 i) eq)
    exact Prod.ext (Subtype.ext (funext fun i => (column i).1))
      (funext fun i => (column i).2)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

end EarlySaturation
