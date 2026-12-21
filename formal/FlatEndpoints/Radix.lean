import Mathlib

/-! Mixed-radix recovery reads the low residue, then removes the whole digit. -/

namespace FlatEndpoints.Radix

variable {A B : Type*} {m n : ℕ}

/-- Digits may be larger than the radix. Their residues must identify the inputs. -/
def Faithful (n : ℕ) (u : A → ℕ) : Prop :=
  Function.Injective fun a ↦ u a % n

theorem snoc {u : A → ℕ} {v : B → ℕ}
    (hu : Faithful m u) (hv : Faithful n v) (hn : 0 < n) :
    Faithful (m * n) (fun z : A × B ↦ u z.1 * n + v z.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ (h : u a * n + v b ≡ u a' * n + v b' [MOD m * n])
  have low := Nat.ModEq.of_mul_left m h
  have hb : b = b' := hv (by
    simpa only [Nat.ModEq, Nat.mul_comm (u _) n, Nat.mul_add_mod] using low)
  subst b'
  have high := Nat.ModEq.mul_right_cancel' hn.ne' (h.add_right_cancel' (v b))
  exact Prod.ext (hu high) rfl

theorem split {a b i j : ℕ} (hi : i < n) (hj : j < n)
    (h : a * n + i ≡ b * n + j [MOD m * n]) :
    a ≡ b [MOD m] ∧ i = j := by
  have low := Nat.ModEq.of_mul_left m h
  have he : i = j := by
    simpa only [Nat.ModEq, Nat.mul_comm a n, Nat.mul_comm b n, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using low
  subst j
  exact ⟨Nat.ModEq.mul_right_cancel' (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
    (h.add_right_cancel' i), rfl⟩

theorem capacity [Fintype A] {u : A → ℕ} (h : Faithful n u) (hn : 0 < n) :
    Fintype.card A ≤ n := by
  let f : A → Fin n := fun a ↦ ⟨u a % n, Nat.mod_lt _ hn⟩
  have hf : Function.Injective f := fun _ _ he ↦ h (congrArg Fin.val he)
  simpa using Fintype.card_le_of_injective f hf

end FlatEndpoints.Radix
