import CutOverlaps.GridLayout

/-! The number of spellings is absorbed by the two original
linear exponents. The same choice works for all b ≤ N and
all dyadic test scales k. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components

def symbolBits (m : ℕ) := Real.log m / Real.log 2

theorem tolerance_add (u v : ℝ) : tolerance (u+v) = tolerance u * tolerance v := by
  rw [tolerance,tolerance,tolerance,neg_add,Real.rpow_add (by norm_num : (0:ℝ) < 2)]

theorem tolerance_count {m : ℕ} (hm : 0 < m) (N : ℕ) :
    tolerance ((N:ℝ)*symbolBits m) = ((m:ℝ)^N)⁻¹ := by
  rw [tolerance,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have eq : Real.log 2 * (-((N:ℝ)*symbolBits m)) = -((N:ℝ)*Real.log m) := by
    unfold symbolBits
    have h := log_two_pos
    field_simp
  rw [eq,Real.exp_neg,exp_card hm]

theorem half_floor (m N : ℕ) :
    tolerance (2+(2+symbolBits m)*(N:ℝ)) = wordFloor m N / 2 / 2 := by
  have h : tolerance 2 = 1/4 := by
    simpa using (show tolerance ((2:ℕ):ℝ) = 1/4 by rw [tolerance_nat]; norm_num)
  rw [tolerance_add,h,tolerance,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have eq : Real.log 2 * (-((2+symbolBits m)*(N:ℝ))) =
      -((N:ℝ) * (2 * Real.log 2 + Real.log m)) := by
    unfold symbolBits
    have p := log_two_pos
    field_simp
  rw [eq,wordFloor]
  ring

variable {A : Type*} [Fintype A] [Nonempty A] {b N : ℕ} {u v : ℝ}

theorem proposal_gap (size : b ≤ N) (slack : u + N*symbolBits (Fintype.card A) ≤ v) :
    tolerance v ≤ tolerance u / (Fintype.card (Word A b) : ℝ) := by
  have m : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have le : (Fintype.card (Word A b) : ℝ) ≤ (Fintype.card A:ℝ)^N := by
    simpa [Word] using pow_le_pow_right₀ m size
  refine (tolerance_anti slack).trans ?_
  rw [tolerance_add,tolerance_count Fintype.card_pos,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (tolerance_pos _).le
    (Nat.cast_pos.mpr Fintype.card_pos) le

theorem test_exponents (m : ℕ) {τ γ : ℝ} (hp : 0 < τ) (hq : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ L : ℝ, C*N ≤ L →
      1 + N*symbolBits m ≤ τ*L ∧
      2 + (2+symbolBits m)*N + N*symbolBits m ≤ γ*L := by
  let C := max 1 (max ((1+symbolBits m)/τ) ((4+2*symbolBits m)/γ))
  have p : 1+symbolBits m ≤ C*τ :=
    (div_le_iff₀ hp).mp ((le_max_left _ _).trans (le_max_right _ _))
  have q : 4+2*symbolBits m ≤ C*γ :=
    (div_le_iff₀ hq).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro N hn L hL
  have t : (1:ℝ) ≤ N := by exact_mod_cast hn
  constructor
  · linarith only [t,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left hL hp.le]
  · linarith only [t,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left hL hq.le]

end CutOverlaps.Grid
