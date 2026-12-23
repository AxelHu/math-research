import CutOverlaps.PlaceSelectMount
import CutOverlaps.PlaceSelectFocus

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {v : Place} {D : Finset Mat} {X : Mat} {C : ℝ}

theorem Focus.scale (h : Focus v C X) {t : ℂ} (ht : t ≠ 0) : Focus v C (t • X) := by
  constructor
  · rw [smul_apply,smul_eq_mul,map_mul]
    exact mul_pos (v.pos ht) h.top
  intro i j off
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul,
    mul_left_comm (32*C*C)]
  exact mul_le_mul_of_nonneg_left (h.bound _ _ off) (v.nonneg _)

theorem Focus.concentrate (main : X 0 0 ≠ 0) (t : ℂ) (small : v t < 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, Focus v C (diag2 1 (t^n) * X * diag2 1 (t^n)) := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg t) small
  have a := (lim.mul_const (v (X 0 1))).const_mul (32*C*C)
  have b := (lim.mul_const (v (X 1 0))).const_mul (32*C*C)
  have c := ((lim.mul_const (v (X 1 1))).mul lim).const_mul (32*C*C)
  simp only [zero_mul,mul_zero] at a b c
  filter_upwards [a.eventually (gt_mem_nhds (v.pos main)), b.eventually
    (gt_mem_nhds (v.pos main)), c.eventually (gt_mem_nhds (v.pos main))] with n e f k
  constructor
  · simpa only [diag_right,diag_left,if_true,mul_one,one_mul] using v.pos main
  intro i j off
  simp only [diag_right,diag_left]
  fin_cases i <;> fin_cases j <;> simp at off ⊢
  · simpa only [mul_comm (v (X 0 1))] using e.le
  · exact f.le
  · exact k.le

namespace Prox

theorem shrinking (g : Prox v D) (Y : Mat) (nz : g.coords Y 0 0 ≠ 0) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, Focus v C (g.coords (g.G^n * Y * g.G^n)) := by
  have small : v (g.b / g.a) < 1 := by
    rw [map_div₀,div_lt_one (v.pos g.an)]
    exact g.gt
  filter_upwards [Focus.concentrate nz _ small C] with n hn
  have p := pow_ne_zero n g.an
  have eq : diag2 (g.a^n) (g.b^n) = g.a^n • diag2 1 ((g.b/g.a)^n) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2,div_pow]
    exact (mul_div_cancel₀ _ p).symm
  rw [coords_mul,coords_mul,coords_power,eq,smul_mul_assoc,smul_mul_assoc,mul_smul_comm]
  exact (hn.scale p).scale p

end Prox

end CutOverlaps.PlaceSelect
