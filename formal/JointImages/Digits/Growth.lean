import JointImages.Digits.Layers

/-!
# A common small-growth seed

The formal arrays may have massive evaluation collisions. Their exact image
cardinalities still have logarithm bounded by a polynomial in the degree.
Two consecutive layers must therefore have small relative logarithmic growth.
-/

open Finset Filter Real
noncomputable section
namespace JointImages.Digits

theorem exponential_margin (d : ℕ) {a : ℝ} (ha : 1 < a) (C : ℝ) (hC : 0 ≤ C)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 1) ^ d < b * a ^ n := by
  have h := ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d ha).const_mul_left
    (C * 2 ^ d)).bound (show 0 < b / 2 by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have ha' : 0 < a := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C * 2 ^ d * (n : ℝ) ^ d),
    abs_of_nonneg (by positivity : 0 ≤ a ^ n)] at hn
  calc
    _ ≤ C * (2 * (n : ℝ)) ^ d := by gcongr; linarith
    _ = C * 2 ^ d * (n : ℝ) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ b / 2 * a ^ n := hn
    _ < b * a ^ n := by gcongr; linarith

theorem slow_step (N : ℕ → ℕ) (hN : ∀ h, 2 ≤ N h)
    (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hpoly : ∀ h, log (N h) ≤ C * ((h : ℝ) + 1) ^ d) {a : ℝ} (ha : 1 < a) :
    ∃ h, (N (h + 1) : ℝ) ≤ (N h : ℝ) ^ a := by
  by_contra! he
  have hpos (h : ℕ) : (0 : ℝ) < N h := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hN h)
  have hlarge (h : ℕ) : log 2 * a ^ h ≤ log (N h) := by
    induction h with
    | zero =>
      rw [pow_zero, mul_one]
      exact log_le_log (by norm_num) (by exact_mod_cast hN 0)
    | succ h ih =>
      have hl := log_lt_log (rpow_pos_of_pos (hpos h) a) (he h)
      rw [log_rpow (hpos h)] at hl
      rw [pow_succ, ← mul_assoc, mul_comm _ a]
      exact (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ a)).trans hl.le
  obtain ⟨n, hn⟩ := (exponential_margin d ha C hC (log_pos (by norm_num : (1 : ℝ) < 2))).exists
  exact hn.not_ge ((hlarge n).trans (hpoly n))

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem layer_log_bound (c : J → ℝ) {R : ℕ} (hR : 2 ≤ R) (h : ℕ) :
    log (layer c h (R ^ h)).card ≤ log R * ((h : ℝ) + 1) ^ (Fintype.card J + 1) := by
  have hp : 0 < R ^ h := pow_pos (by omega) _
  have hR' : R ^ h + 1 ≤ R ^ (h + 1) := by
    rw [pow_succ]
    exact (show R ^ h + 1 ≤ R ^ h * 2 by omega).trans (Nat.mul_le_mul_left _ hR)
  have hu : (layer c h (R ^ h)).card ≤ R ^ ((h + 1) ^ (Fintype.card J + 1)) := by
    refine (card_layer_le c h _).trans ?_
    rw [pow_succ' (h + 1) (Fintype.card J), pow_mul]
    exact Nat.pow_le_pow_left hR' _
  have hp' := two_le_card_layer c h _ hp
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < (layer c h (R ^ h)).card by omega))
    (show ((layer c h (R ^ h)).card : ℝ) ≤ (R : ℝ) ^ ((h + 1) ^ (Fintype.card J + 1))
      by exact_mod_cast hu)
  rw [log_pow, mul_comm] at hlog
  push_cast at hlog
  exact hlog

/-- An arbitrarily small common exact growth exponent. The maps may have
different numbers of variables, indexed by a finite dependent family. -/
theorem small_seed {F : Type*} [Fintype F] [DecidableEq F]
    {I : F → Type*} [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)]
    (c : ∀ f, I f → ℝ) {a : ℝ} (ha : 1 < a) :
    ∃ A : Finset ℝ, 2 ≤ A.card ∧
      ∀ f, ((outputs (c f) A).card : ℝ) ≤ (A.card : ℝ) ^ a := by
  let b : (Σ f, I f) → ℝ := fun j => c j.1 j.2
  let R := Fintype.card (Σ f, I f) + 2
  have hR : 2 ≤ R := by unfold R; omega
  let P := fun h => layer b h (R ^ h)
  have hp (h : ℕ) : 2 ≤ (P h).card := two_le_card_layer b h _ (pow_pos (by omega) _)
  obtain ⟨h, hh⟩ := slow_step (fun h => (P h).card) hp _ (log R)
    (log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))) (layer_log_bound b hR) ha
  refine ⟨P h, hp h, fun f => le_trans ?_ hh⟩
  have hi : Fintype.card (I f) ≤ R := by
    refine (Fintype.card_le_of_injective (Sigma.mk f : I f → (Σ f, I f))
      (fun _ _ he => eq_of_heq (Sigma.mk.inj he).2)).trans ?_
    exact Nat.le_add_right _ _
  have hs : outputs (c f) (P h) ⊆ P (h + 1) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    refine sum_layer b (B := R ^ h) _ (fun i => mul_layer b ⟨f, i⟩ (x i).property) ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hi
  exact_mod_cast card_le_card hs

end JointImages.Digits
