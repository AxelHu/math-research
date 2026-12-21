import Mathlib

/-! Splitting the binary positions of a word between two independent alphabets. -/

namespace FlatEndpoints.Fields

variable {d : ℕ}

/-- The bits assigned to a given set of places. Position zero is the low bit. -/
abbrev Bits (S : Finset (Fin d)) := ↥S → Fin 2

theorem card_bits (S : Finset (Fin d)) :
    Fintype.card (Bits S) = 2 ^ S.card := by
  simp [Bits]

theorem joint_card (S : Finset (Fin d)) :
    Fintype.card (Bits S) * Fintype.card (Bits Sᶜ) = 2 ^ d := by
  rw [card_bits, card_bits, ← pow_add, Finset.card_add_card_compl, Fintype.card_fin]

def extend {S : Finset (Fin d)} (x : Bits S) (i : Fin d) : ℕ :=
  if h : i ∈ S then (x ⟨i, h⟩).val else 0

def number {S : Finset (Fin d)} (x : Bits S) : ℕ :=
  Nat.ofDigits 2 (List.ofFn (extend x))

private theorem add_columns (f g : Fin d → ℕ) :
    Nat.ofDigits 2 (List.ofFn (fun i ↦ f i + g i)) =
      Nat.ofDigits 2 (List.ofFn f) + Nat.ofDigits 2 (List.ofFn g) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.ofFn_succ, Nat.ofDigits_cons]
    rw [ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)]
    omega

variable {S : Finset (Fin d)}

private theorem valid (x : Bits S) (y : Bits Sᶜ) :
    ∀ a ∈ List.ofFn (fun i ↦ extend x i + extend y i), a < 2 := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  by_cases h : i ∈ S
  · simpa [extend, h] using (x ⟨i, h⟩).isLt
  · have h' : i ∈ Sᶜ := Finset.mem_compl.mpr h
    simpa [extend, h, h'] using (y ⟨i, h'⟩).isLt

theorem sum_lt (x : Bits S) (y : Bits Sᶜ) : number x + number y < 2 ^ d := by
  unfold number
  rw [← add_columns]
  simpa only [List.length_ofFn] using Nat.ofDigits_lt_base_pow_length (by decide) (valid x y)

theorem separate {x x' : Bits S} {y y' : Bits Sᶜ}
    (h : number x + number y = number x' + number y') : x = x' ∧ y = y' := by
  unfold number at h
  rw [← add_columns, ← add_columns] at h
  have he := List.ofFn_injective (Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
    (by simp) (valid x y) (valid x' y') h)
  constructor
  · funext i
    apply Fin.ext
    simpa [extend, i.property] using congrFun he i.val
  · funext i
    apply Fin.ext
    have hi := Finset.mem_compl.mp i.property
    simpa [extend, hi, i.property] using congrFun he i.val

end FlatEndpoints.Fields
