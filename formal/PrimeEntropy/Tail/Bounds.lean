import PrimeEntropy.Tail.Matching
import PrimeEntropy.Shift.Pinsker

/-!
# Entropy cost of a tail collision

We normalize only when the two masses are positive. The event in the
mixing inequality may be arbitrary. For a free involution we use the
cut furnished by `collision_cut`.
-/

noncomputable section
open Finset EntropySubgroups.Section

namespace PrimeEntropy.Tail

private theorem gain_scalar {x y a b hP hQ hM p q : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (h : b * x / (b * x + a * y) * hP + a * y / (b * x + a * y) * hQ +
      2 * (a * y / (b * x + a * y)) * (b * x / (b * x + a * y)) * (p - q)^2 ≤ hM) :
    2 * a * b * (y * (x * p) - x * (y * q))^2 ≤
      x * y * ((b * x + a * y) * ((b * x + a * y) * hM - b * (x * hP) - a * (y * hQ))) := by
  have hm : 0 < b * x + a * y := by positivity
  field_simp at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hx hy).le]

variable {α : Type*} [Fintype α]

private theorem scaled_gain {x y a b : ℝ} {P Q : α → ℝ}
    (hP : IsLaw P) (hQ : IsLaw Q) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (S : Finset α) :
    2 * a * b * (y * (∑ i ∈ S, x * P i) - x * (∑ i ∈ S, y * Q i))^2 ≤
      x * y * ((b * x + a * y) * J a b (fun i => x * P i) (fun i => y * Q i)) := by
  let m := b * x + a * y
  have hm : 0 < m := by unfold m; positivity
  let θ := a * y / m
  have h0 : 0 ≤ θ := (div_pos (mul_pos ha hy) hm).le
  have h1 : θ ≤ 1 := (div_le_one hm).mpr (le_add_of_nonneg_left (mul_pos hb hx).le)
  have hθ : 1 - θ = b * x / m := by
    unfold θ
    rw [← div_self hm.ne', ← sub_div]
    unfold m
    rw [add_sub_cancel_right]
  have hB : blend a b (fun i => x * P i) (fun i => y * Q i) =
      fun i => m * Shift.mix θ P Q i := by
    funext i
    rw [blend, Shift.mix, hθ, mul_add, ← mul_assoc m, mul_div_cancel₀ _ hm.ne']
    unfold θ
    rw [← mul_assoc m, mul_div_cancel₀ _ hm.ne']
    ring
  have h := Shift.pinsker hP hQ h0 h1 S
  rw [hθ] at h
  rw [← mul_sum, ← mul_sum, J, hB, Φ_scale, Φ_eq_H (Shift.mix_isLaw hP hQ h0 h1),
    Φ_scale, Φ_scale, Φ_eq_H hP, Φ_eq_H hQ]
  exact gain_scalar hx hy ha hb h

variable {T U : α → ℝ} {a b : ℝ}

private theorem normalize {A : α → ℝ} (hA : ∀ i, 0 ≤ A i) (hx : 0 < ∑ i, A i) :
    ∃ P : α → ℝ, IsLaw P ∧ A = fun i => (∑ j, A j) * P i := by
  refine ⟨fun i => A i / ∑ j, A j, ⟨fun i => div_nonneg (hA i) hx.le, ?_⟩, ?_⟩
  · rw [← sum_div, div_self hx.ne']
  · funext i
    exact (mul_div_cancel₀ _ hx.ne').symm

/-- A two-cell lower bound on the homogeneous mixing gain. -/
theorem event_le_J (hT : ∀ i, 0 ≤ T i) (hU : ∀ i, 0 ≤ U i)
    (ha : 0 < a) (hb : 0 < b) (S : Finset α) :
    2 * a * b * ((∑ i, U i) * (∑ i ∈ S, T i) - (∑ i, T i) * (∑ i ∈ S, U i))^2 ≤
      (∑ i, T i) * (∑ i, U i) *
        ((b * (∑ i, T i) + a * (∑ i, U i)) * J a b T U) := by
  rcases (sum_nonneg (s := univ) (fun i _ => hT i)).eq_or_lt with hx | hx
  · simp [zero_of_sum_zero hT hx.symm]
  rcases (sum_nonneg (s := univ) (fun i _ => hU i)).eq_or_lt with hy | hy
  · simp [zero_of_sum_zero hU hy.symm]
  obtain ⟨P, hP, he⟩ := normalize hT hx
  obtain ⟨Q, hQ, hf⟩ := normalize hU hy
  have h := scaled_gain hP hQ hx hy ha hb S
  rw [← he, ← hf] at h
  exact h

/-- Mixing two nonnegative tails cannot decrease their total entropy. -/
theorem J_nonneg (hT : ∀ i, 0 ≤ T i) (hU : ∀ i, 0 ≤ U i) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ J a b T U := by
  rcases (sum_nonneg (s := univ) (fun i _ => hT i)).eq_or_lt with hx | hx
  · exact (J_zero_left (zero_of_sum_zero hT hx.symm) a b U).ge
  rcases (sum_nonneg (s := univ) (fun i _ => hU i)).eq_or_lt with hy | hy
  · exact (J_zero_right (zero_of_sum_zero hU hy.symm) a b T).ge
  have h := event_le_J hT hU ha hb ∅
  simp only [sum_empty, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (mul_pos hx hy))
    (add_pos (mul_pos hb hx) (mul_pos ha hy))

/-- A fixed-point-free involution with a large cross term has a mixing cost. -/
theorem collision_le {σ : α → α} (hT : ∀ i, 0 ≤ T i) (hU : ∀ i, 0 ≤ U i)
    (ha : 0 < a) (hb : 0 < b) (hσ : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i) :
    (∑ i, T i * U (σ i)) ≤ (∑ i, T i) * (∑ i, U i) / 2 +
      (b * (∑ i, T i) + a * (∑ i, U i)) * J a b T U / (4 * a * b) := by
  rcases (sum_nonneg (s := univ) (fun i _ => hT i)).eq_or_lt with hx | hx
  · have hz := zero_of_sum_zero hT hx.symm
    simp [J_zero_left hz, hz]
  rcases (sum_nonneg (s := univ) (fun i _ => hU i)).eq_or_lt with hy | hy
  · have hz := zero_of_sum_zero hU hy.symm
    simp [J_zero_right hz, hz]
  obtain ⟨S, hS⟩ := collision_cut hT hU hσ hfix
  have h := (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2 * a * b)).trans
    (event_le_J hT hU ha hb S)
  rw [← mul_assoc, mul_comm _ ((∑ i, T i) * (∑ i, U i))] at h
  have h' := le_of_mul_le_mul_left h (mul_pos hx hy)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4 * a * b)]
  linarith only [h']

end PrimeEntropy.Tail
