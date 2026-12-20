import RealMultipliers.Probe

/-! Finite cyclic approximants are exponentially close to the actual multiplier.
The cyclic tail may wind around the word an arbitrary number of times. -/
noncomputable section
open Set Function
namespace RealMultipliers.Probe
open Blocks
variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {x y : ℂ} {q A : ℝ}
  {k : ℕ} (P : Probe Ω φ x q A)
include P

theorem context (w z : List ι) (hz : k ≤ z.length) (hy : y ∈ core Ω φ) :
    LogGap (deriv (word φ w) (word φ z y))
      ((starts (k+1) w z).map (evaluation φ x)).prod
      (w.length * (A * q ^ k)) := by
  have hΩ := P.family.core_subset (P.family.core_stable z hy)
  induction w with
  | nil => simp only [word, deriv_id, starts, List.map_nil, List.prod_nil,
      List.length_nil, Nat.cast_zero, zero_mul]; exact LogGap.refl _
  | cons i w ih =>
    have hlen : ((w ++ z).take k).length = k := by
      rw [List.length_take, List.length_append, Nat.min_eq_left (by omega)]
    have he := P.variation i ((w ++ z).take k) _
      (P.family.core_stable ((w ++ z).drop k) hy)
    have eh : word φ ((w ++ z).take k) (word φ ((w ++ z).drop k) y) =
        word φ w (word φ z y) := by
      change (word φ ((w ++ z).take k) ∘ word φ ((w ++ z).drop k)) y = _
      rw [← word_append, List.take_append_drop, word_append, comp_apply]
    rw [eh, hlen] at he
    have hd := ((P.family.letter i).hol _ (P.family.maps w hΩ)).differentiableAt.hasDerivAt.comp
      _ (P.family.hol w _ hΩ).differentiableAt.hasDerivAt
    rw [word, hd.deriv, starts, List.cons_append, List.take_succ_cons,
      List.map_cons, List.prod_cons, evaluation, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * _)]
    exact he.mul ih

omit P in
theorem repeated_fixed (w : List ι) (hy : word φ w y = y) (n : ℕ) :
    word φ (copies w n) y = y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, word_append, comp_apply, ih, hy]

theorem terminal (w : List ι) (hw : w ≠ []) (hy : y ∈ Ω) (hf : word φ w y = y)
    (k : ℕ) :
    LogGap (deriv (word φ w) y) (approximant φ x (k+1) w)
      (w.length * (A * q ^ k)) := by
  have hy' : y ∈ core Ω φ := hf ▸ P.family.maps_core ⟨w, hw, rfl⟩ hy
  have hlen : k ≤ (copies w (k+1)).length := by
    rw [copies_length]
    exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hw))
  have h := P.context w _ hlen hy'
  rw [repeated_fixed w hf] at h
  exact h

end RealMultipliers.Probe
