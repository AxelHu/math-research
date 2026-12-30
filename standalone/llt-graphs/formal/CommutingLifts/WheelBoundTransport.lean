module
public import CommutingLifts.WheelBoundPoles

/-!
# Alternating extraction when all nonidentity shifts leave a given prefix box
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WheelBound

open Finset
open scoped Classical

namespace Transport

variable {σ : Type*} {τ : Type*} [Fintype τ]
variable {R : Type*} [CommRing R]

def read (s : τ → R) (d : σ → ℤ) (cost : τ → σ → ℤ) (f : (σ → ℤ) → R) :=
  ∑ t, s t * f (d - cost t)

theorem isolated (s : τ → R) (d : σ → ℤ) (cost : τ → σ → ℤ)
    (f : (σ → ℤ) → R) (e : τ)
    (h₀ : cost e = 0) (h₁ : s e = 1)
    (h : ∀ t, t ≠ e → ∃ i, d i < cost t i)
    (hf : ∀ v : σ → ℤ, (∃ i, v i < 0) → f v = 0) :
    read s d cost f = f d := by
  unfold read
  rw [sum_eq_single e]
  · rw [h₀, sub_zero, h₁, one_mul]
  · intro t _ ht
    obtain ⟨i, hi⟩ := h t ht
    rw [hf _ ⟨i, by simpa using hi⟩, mul_zero]
  · simp

theorem delete (s : τ → R) (d : σ → ℤ) (cost : τ → σ → ℤ)
    (f : (σ → ℤ) → R) (i : σ) (hd : d i = 0)
    (hc : ∀ t, 0 ≤ cost t i)
    (hf : ∀ v : σ → ℤ, v i < 0 → f v = 0) :
    read s d cost f = ∑ t with cost t i = 0, s t * f (d - cost t) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro t _ ht
  have hne : cost t i ≠ 0 := by simpa using ht
  have hp := lt_of_le_of_ne (hc t) (Ne.symm hne)
  rw [hf _ (by simp [hd, hp]), mul_zero]

omit [Fintype τ] in
theorem grouped (g h : τ → ℕ) (S : Finset τ)
    (hle : ∀ t ∈ S, g t ≤ h t)
    (he : ∑ t ∈ S, h t ≤ ∑ t ∈ S, g t) :
    ∀ t ∈ S, g t = h t :=
  (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) he)

end Transport

end WheelBound

end
end CommutingLifts
