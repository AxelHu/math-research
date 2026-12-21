import FlatEndpoints.Fields
import FlatEndpoints.Radix

/-! A coarse sum and its assigned low bits recover the pair. The middle
    binary positions can be arbitrarily numerous. -/

noncomputable section

namespace FlatEndpoints.Codes

open Fields Radix

variable {A : Type*} {R g d : ℕ}

/-- A is the set of pairs of coarse positions. Only the size of each fibre
of the coarse sum modulo R is needed. -/
theorem labels [Fintype A] (b : A → ℕ) (V : Finset (Fin d))
    (h : ∀ r : ℕ, Fintype.card {a : A // b a % R = r} ≤ 2 ^ V.card) :
    ∃ v : A → Bits V, ∀ a a' : A, b a ≡ b a' [MOD R] → v a = v a' → a = a' := by
  classical
  have aux (r : ℕ) : Nonempty ({a : A // b a % R = r} ↪ Bits V) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_bits]; exact h r)
  let f := fun r ↦ Classical.choice (aux r)
  refine ⟨fun a ↦ f (b a % R) ⟨a, rfl⟩, ?_⟩
  intro a a' hab he
  have move (r : ℕ) (hr : b a % R = r) : f (b a % R) ⟨a, rfl⟩ = f r ⟨a, hr⟩ := by
    subst r
    rfl
  have he' := (move (b a' % R) hab).symm.trans he
  exact congrArg Subtype.val ((f _).injective he')

abbrev Row (A : Type*) (S : Finset (Fin g)) (T : Finset (Fin d)) :=
  A × Bits S × Bits Sᶜ × Bits T

variable {S : Finset (Fin g)} {T : Finset (Fin d)}

def raw (b : A → ℕ) (z : Row A S T) : ℕ :=
  (b z.1 * 2 ^ g + (number z.2.1 + number z.2.2.1)) * 2 ^ d + number z.2.2.2

def corrected (b : A → ℕ) (v : A → Bits Tᶜ) (z : Row A S T) : ℕ :=
  raw b z + number (v z.1)

theorem assign [Fintype A] (b : A → ℕ) (S : Finset (Fin g)) (T : Finset (Fin d))
    (h : ∀ r : ℕ, Fintype.card {a : A // b a % R = r} ≤ 2 ^ Tᶜ.card) :
    ∃ v : A → Bits Tᶜ,
      Faithful (R * 2 ^ g * 2 ^ d) (corrected (S := S) b v) ∧
      ∀ z : Row A S T, raw b z ≤ corrected b v z ∧ corrected b v z < raw b z + 2 ^ d := by
  obtain ⟨v, hv⟩ := labels b Tᶜ h
  refine ⟨v, ?_, ?_⟩
  · rintro ⟨a,x,y,u⟩ ⟨a',x',y',u'⟩ he
    simp only [corrected, raw, Nat.add_assoc] at he
    have p := Radix.split (sum_lt u (v a)) (sum_lt u' (v a')) he
    have q := Radix.split (sum_lt x y) (sum_lt x' y') p.1
    obtain ⟨hu, ht⟩ := separate p.2
    obtain ⟨hx, hy⟩ := separate q.2
    have ha := hv a a' q.1 ht
    exact Prod.ext ha (Prod.ext hx (Prod.ext hy hu))
  intro z
  have hlt := sum_lt z.2.2.2 (v z.1)
  unfold corrected
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩

theorem row_card [Fintype A] (S : Finset (Fin g)) (T : Finset (Fin d)) :
    Fintype.card (Row A S T) * 2 ^ Tᶜ.card = Fintype.card A * 2 ^ g * 2 ^ d := by
  have h := joint_card T
  rw [card_bits Tᶜ] at h
  simp only [Row, Fintype.card_prod]
  rw [← mul_assoc (Fintype.card (Bits S)), joint_card, mul_assoc, mul_assoc, h, mul_assoc]

end FlatEndpoints.Codes
