import AtomicProfiles.Length
import Mathlib.Tactic.FieldSimp

/-! Summable slack for sparse message lengths. -/

noncomputable section
namespace AtomicProfiles
open Finset

def spare (a x : ℝ) : ℝ := min x (a^2 / x)

private def potential (a x : ℝ) : ℝ := 6 * a * x / (a+x)

lemma spare_nonneg {a x : ℝ} (hx : 0 ≤ x) : 0 ≤ spare a x :=
  le_min hx (div_nonneg (sq_nonneg _) hx)

lemma spare_small {a x : ℝ} (hx : 0 < x) (hle : x ≤ a) :
    spare a x = x := by
  apply min_eq_left
  exact (le_div_iff₀ hx).mpr (by nlinarith only [pow_le_pow_left₀ hx.le hle 2])

lemma spare_large {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    spare a x = a^2 / x := by
  apply min_eq_right
  exact (div_le_iff₀ (ha.trans_le hx)).mpr (by
    nlinarith only [pow_le_pow_left₀ ha.le hx 2])

private lemma step {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    spare a x ≤ potential a (2*x) - potential a x := by
  have he : potential a (2*x) - potential a x = 6*a^2*x / ((a+2*x)*(a+x)) := by
    unfold potential
    field_simp
    ring
  rw [he]
  rcases le_total x a with h|h
  · rw [spare_small hx h, le_div_iff₀ (by positivity)]
    have h₁ : a+2*x ≤ 3*a := by linarith only [h]
    have h₂ : a+x ≤ 2*a := by linarith only [h]
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₃ hx.le]
  · rw [spare_large ha h, div_le_div_iff₀ hx (by positivity)]
    have h₁ : a+2*x ≤ 3*x := by linarith only [h]
    have h₂ : a+x ≤ 2*x := by linarith only [h]
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg a)]

theorem sum_spare {a : ℝ} {N : ℕ → ℕ} (ha : 0 < a)
    (hp : ∀ j, 0 < N j) (hN : ∀ j, N (j+1) = 2 * N j) (J : ℕ) :
    ∑ j ∈ range J, spare a (N j) ≤ 6*a := by
  let V := fun j => potential a (N j)
  have h (j) : spare a (N j) ≤ V (j+1) - V j := by
    simp only [V, hN, Nat.cast_mul, Nat.cast_ofNat]
    exact step ha (by exact_mod_cast hp j)
  have ht := sum_le_sum (s := range J) (fun j _ => h j)
  rw [sum_range_sub V] at ht
  have hlo : 0 ≤ V 0 := by unfold V potential; positivity
  have hhi : V J ≤ 6*a := by
    unfold V potential
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg a]
  linarith only [ht,hlo,hhi]

end AtomicProfiles
