module

public import OrderedGluing.CyclicGram

@[expose] public section

/-!
# A loss factor for each active coordinate

The assembled coefficient is (n²-1)/(24 n²), including n = 1.
-/

noncomputable section
namespace OrderedPhases.Power.Residues

variable {n : ℕ} [NeZero n]

def constant (n : ℕ) := ((n:ℝ)^2 - 1) / (24 * (n:ℝ)^2)

theorem gram_upper (z : Circle) (x u v : ZMod n) :
    2*(n:ℝ)^2 * ‖gram (uniform n) (table z x) u v‖ ≤
      2*(n:ℝ)^2 - ((u-v).val:ℝ) * ((n:ℝ)-(u-v).val) * chord (z^n)^2 := by
  have h := gram_norm z x u v
  linear_combination h + sq_nonneg ((n:ℝ)*(1 - ‖gram (uniform n) (table z x) u v‖))

theorem gram_row (z : Circle) (x u : ZMod n) :
    avg (uniform n) (fun v => ‖gram (uniform n) (table z x) u v‖) ≤
      1 - 2 * constant n * chord (z^n)^2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun v _ => gram_upper z x u v)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ZMod.card, ← Finset.sum_mul, cyclic_sum] at he
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hh (v : ZMod n) : (uniform n).mass v = 1 / n := rfl
  simp only [avg, hh, ← Finset.mul_sum, constant]
  field_simp
  apply le_of_mul_le_mul_left _ hn
  linarith only [he]

theorem energy_upper (z : Circle) (x : ZMod n) :
    energy (uniform n) (uniform n) (table z x) ≤ 1 - 2 * constant n * chord (z^n)^2 := by
  exact (avg_mono _ (gram_row z x)).trans_eq (avg_const _ _)

theorem factor_nonneg (n : ℕ) [NeZero n] (z : Circle) :
    0 ≤ 1 - constant n * chord (z^n)^2 := by
  linarith [(energy_nonneg _ _ _).trans (energy_upper z (0 : ZMod n))]

theorem energy_sq (z : Circle) (x : ZMod n) :
    energy (uniform n) (uniform n) (table z x) ≤ (1 - constant n * chord (z^n)^2)^2 := by
  apply (energy_upper _ _).trans
  linarith [sq_nonneg (constant n * chord (z^n)^2)]

end OrderedPhases.Power.Residues
