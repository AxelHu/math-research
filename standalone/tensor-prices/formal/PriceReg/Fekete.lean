module

public import PriceReg.Slope

/-!
# Uniform growth bounds and the Fekete limit

For any slope strictly above the asymptotic one, a single power already
has smaller average cost. Removing blocks of that length leaves a bounded
remainder. This affine bound holds also at n = 0, which is useful for
mixed products with a vanishing exponent.
-/

@[expose] public section

noncomputable section

namespace PhasePrices.Gauge

open Filter Topology

variable {T : Type*} [CommMonoid T] {S : Model T} {f : T → ℝ}

theorem compare_slopes {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ C + n * b) :
    a ≤ b := by
  by_contra! hba
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (a - b))
  have he := (div_lt_iff₀ (sub_pos.mpr hba)).mp hn
  linarith only [he,h n]

variable (h : Gauge S f)
include h

/-- Uniform affine control with any slope above the asymptotic price. -/
theorem affine_bound (x : T) {r : ℝ} (hr : regularization f x < r) :
    ∃ C : ℝ, ∀ n : ℕ, f (x ^ n) ≤ C + n * r := by
  have hex : ∃ k : ℕ, f (x ^ k) < k * r := by
    by_contra! hno
    exact hr.not_ge (le_regularization hno)
  obtain ⟨k,hk⟩ := hex
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz,pow_zero,h.unit,Nat.cast_zero,zero_mul] at hk
    exact lt_irrefl _ hk
  refine ⟨k * |f x - r|,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with hn | hn
    · have hsmall : (n : ℝ) * (f x - r) ≤ k * |f x - r| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n)).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (abs_nonneg _))
      linarith only [h.upper_power x n,hsmall]
    have hrest := ih (n - k) (by omega)
    have he := h.sub (x ^ k) (x ^ (n - k))
    rw [← pow_add,Nat.add_sub_of_le hn] at he
    rw [Nat.cast_sub hn] at hrest
    linarith only [he,hrest,hk]

theorem regularization_le_of_affine {x : T} {C r : ℝ}
    (hb : ∀ n : ℕ, f (x ^ n) ≤ C + n * r) : regularization f x ≤ r :=
  compare_slopes fun n => (h.regularization_mem x n).trans (hb n)

/-- The order-theoretic definition computes the usual Fekete limit. -/
theorem regularization_tendsto (x : T) :
    Tendsto (fun n : ℕ => f (x ^ n) / n) atTop (𝓝 (regularization f x)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    refine eventually_atTop.mpr ⟨1,fun n hn => ha.trans_le ?_⟩
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hp,mul_comm]
    exact h.regularization_mem x n
  intro b hb
  obtain ⟨r,hr,hrb⟩ := exists_between hb
  obtain ⟨C,hC⟩ := h.affine_bound x hr
  obtain ⟨k,hk⟩ := exists_nat_gt (C / (b - r))
  refine eventually_atTop.mpr ⟨k + 1,fun n hn => ?_⟩
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn' : C < n * (b - r) := (div_lt_iff₀ (sub_pos.mpr hrb)).mp
    (hk.trans (Nat.cast_lt.mpr hn))
  rw [div_lt_iff₀ hp]
  linarith only [hn',hC n]

end PhasePrices.Gauge
