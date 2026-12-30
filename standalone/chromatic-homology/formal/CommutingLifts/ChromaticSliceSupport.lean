module
public import CommutingLifts.ChromaticSliceConcentration

/-!
# Uniform high-degree bound and support reduction in the two remaining degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}

variable {b : V → ℕ} {i j : V}

/-- No pair of exterior vertices can leave two or more units unused
in a nonzero evaluation. At high degrees the shift itself supplies them. -/
theorem Relations.spare (hu : Relations N r u) (hij : i ≠ j)
    (hi : b i = 0) (hj : b j = 0) (hw : (∑ l, b l) + r ≤ N)
    (h : ∀ k l, k ≠ l → b k + b l + 2 ≤ (∑ a, b a) + r) : u i j b = 0 := by
  by_cases hd : ∀ k, 2 * b k < (∑ l, b l) + r
  · exact hu.dispersed hij hi hj hw hd
  obtain ⟨k, hk⟩ := not_forall.mp hd
  have hpos : 0 < b k := by have := h i j hij; omega
  have hik : i ≠ k := by intro he; subst k; omega
  have hjk : j ≠ k := by intro he; subst k; omega
  let a := Function.update b k 0
  have hk0 : a k = 0 := by simp [a]
  have he : b = a + dot k (b k) := by
    ext l
    by_cases hl : l = k
    · subst l; simp [hk0]
    simp [a, hl, dot_ne hl]
  have hs : (∑ l, b l) = (∑ l, a l) + b k := by
    calc
      _ = ∑ l, (a + dot k (b k)) l := congrArg (fun f : V → ℕ ↦ ∑ l, f l) he
      _ = _ := by simp [sum_add_distrib]
  have hb (l) : a l + 2 ≤ (∑ e, a e) + r := by
    by_cases hl : l = k
    · subst l; have := h k i hik.symm; omega
    have := h k l (Ne.symm hl)
    have : a l = b l := by simp [a, hl]
    omega
  rw [he]
  exact hu.concentrated hij hik hjk (by simp [a, hi, hik]) (by simp [a, hj, hjk]) hk0
    rfl hb (by omega) (by omega)

/-- The full integral transpose kernel is zero in every target group
in degrees greater than the critical degree plus one. -/
theorem Relations.high (hu : Relations N r u) (hr : 2 ≤ r) (hij : i ≠ j)
    (hi : b i = 0) (hj : b j = 0) (hw : (∑ l, b l) + r ≤ N) : u i j b = 0 :=
  hu.spare hij hi hj hw fun _ _ h ↦ Nat.add_le_add (pair_le_total b h) hr

/-- For all shifts at once: a support with at least `6-r` vertices vanishes. -/
theorem Relations.largeSupport (hu : Relations N r u) (hij : i ≠ j)
    (hi : b i = 0) (hj : b j = 0) (hw : (∑ l, b l) + r ≤ N)
    (h : 4 ≤ #{k | 0 < b k} + r) : u i j b = 0 := by
  have he : (∑ l, b l) = (∑ l, (b l - 1)) + #{k | 0 < b k} := by
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by split <;> omega
  apply hu.spare hij hi hj hw
  intro k l hkl
  have hsum : b k - 1 + (b l - 1) ≤ ∑ t, (b t - 1) :=
    pair_le_total (fun a ↦ b a - 1) hkl
  omega

end ChromaticSlice

end
end CommutingLifts
