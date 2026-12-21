import CutOverlaps.AngleExponents
import CutOverlaps.TestScale
import Mathlib.Analysis.SpecificLimits.Normed

/-! Any fixed polynomial cost is paid by a prescribed positive
exponent. The coefficient of N is chosen only after the entropy
gaps and the geometric list exponent are known. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Angles
open Components Grid

theorem polynomial_payment {δ : ℝ} (pos : 0 < δ) (C : ℝ) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, C * (L:ℝ)^k * tolerance (δ*L) ≤ 1 := by
  have small : tolerance δ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos pos)
  have tend := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (tolerance_pos δ).le small).const_mul C
  rw [mul_zero] at tend
  filter_upwards [tend.eventually (gt_mem_nhds zero_lt_one)] with L good
  have eq : tolerance (δ*L) = tolerance δ ^ L := by
    rw [tolerance,tolerance,←neg_mul,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast]
  rw [eq,mul_assoc]
  exact good.le

variable {D d₀ : ℝ} (e : Exponents D d₀)

theorem Exponents.angle_count (C : ℝ) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ P : ℝ, P * tolerance (d₀*L) ≤ C * (L:ℝ)^k →
      P * tolerance ((d₀+e.δ)*L) ≤ 1 := by
  filter_upwards [polynomial_payment e.loss C k] with L pay
  intro P size
  rw [add_mul,tolerance_add,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right size (tolerance_pos _).le).trans pay

theorem Exponents.coefficient (E : ℝ) :
    ∃ W : ℕ, 0 < W ∧ ∀ N L : ℕ, W*N ≤ L → E*N ≤ e.margin*L := by
  obtain ⟨W,large⟩ := exists_nat_gt (max 0 (E/e.margin))
  have pos : 0 < W := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) large)
  have high := (div_lt_iff₀ e.margin_pos).mp (lt_of_le_of_lt (le_max_right _ _) large)
  refine ⟨W,pos,fun N L size => ?_⟩
  have le := mul_le_mul_of_nonneg_left
    (show (W:ℝ)*N ≤ L by exact_mod_cast size) e.margin_pos.le
  linarith only [le,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem Exponents.list_payment (E : ℝ) :
    ∃ W : ℕ, 0 < W ∧ ∀ C : ℝ, ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, W*N ≤ L →
      ∀ J : ℝ, J * tolerance (e.τ*L) ≤ C * (L:ℝ)^k →
        J * tolerance (e.a*L) ≤ tolerance (E*N) * tolerance (e.d*L) := by
  obtain ⟨W,hW,slope⟩ := e.coefficient E
  refine ⟨W,hW,fun C k => ?_⟩
  filter_upwards [polynomial_payment e.margin_pos C k] with L pay
  intro N long J cost
  have enough := slope N L long
  have split : e.a*L = e.τ*L + e.margin*L + (e.margin*L + e.d*L) := by
    unfold margin
    ring
  have prepaid : J * tolerance (e.τ*L + e.margin*L) ≤ 1 := by
    rw [tolerance_add,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right cost (tolerance_pos _).le).trans pay
  rw [split,tolerance_add,←mul_assoc,←tolerance_add (E*N)]
  exact (mul_le_of_le_one_left (tolerance_pos _).le prepaid).trans
    (tolerance_anti (add_le_add enough le_rfl))

end CutOverlaps.Angles
