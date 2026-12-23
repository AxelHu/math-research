import CutOverlaps.HistoryGuardBundle

/-! The estimate is read from the first difference in expanding
places, and backwards from a hypothetical equality in contracting
places. The normalization is identical in both tests. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

namespace Bundle
variable (X : Bundle q) (v : AbsoluteValue ℂ ℝ)

theorem tail_bound {B : ℝ} (p : 0 < B)
    (all : ∀ w ∈ X.W, ∀ u ∈ X.W, v (shift q w - shift q u) ≤ B)
    (small : v X.R ≤ 1/2) {δ : ℂ} (h : X.Tail δ) : v δ ≤ 2*B := by
  induction h with
  | zero => rw [map_zero]; positivity
  | push hw hu _ ih =>
    refine (v.add_le _ _).trans ?_
    rw [map_mul]
    have bound := mul_le_mul small ih (v.nonneg _) (by norm_num)
    linarith [all _ hw _ hu]

theorem forward {d e : ℝ} (big : 1 ≤ e)
    (high : d - e ≤ Real.log (v X.L)) (pad : 6*e ≤ Real.log (v X.G))
    (diff : v (shift q w - shift q u) ≤ Real.exp (d + e)) :
    v (X.gap w u) ≤ Real.exp (-e) := by
  have p := v.pos (mul_ne_zero X.ne X.positive)
  rw [gap,map_div₀,div_le_iff₀ p,←Real.exp_log p,←Real.exp_add,
    map_mul,Real.log_mul (v.pos X.ne).ne' (v.pos X.positive).ne']
  exact diff.trans (Real.exp_le_exp.mpr (by linarith))

theorem backward {e : ℝ} (big : 1 ≤ e)
    (low : Real.log (v X.L) ≤ e) (pad : Real.log (v X.G) ≤ -(6*e))
    (tag : Real.log (v X.T) ≤ e)
    (diff : ∀ w ∈ X.W, ∀ u ∈ X.W, v (shift q w - shift q u) ≤ Real.exp e)
    (clash : X.clash w u) :
    v (X.gap w u) ≤ Real.exp (-e) := by
  have left := v.pos X.positive
  have right := v.pos X.ne
  have tip := v.pos X.regular
  have small : v X.R ≤ 1/2 := by
    rw [R,map_mul,map_mul,map_mul,
      ←Real.exp_log left,←Real.exp_log right,←Real.exp_log tip,
      ←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ) < 1/2)]
    have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,Real.exp_le_exp]
    linarith
  obtain ⟨δ,h,eq⟩ := X.opposite clash
  rw [eq,v.map_neg,map_mul,map_mul]
  refine (mul_le_mul_of_nonneg_left (X.tail_bound v (Real.exp_pos _) diff small h)
    (mul_nonneg left.le tip.le)).trans ?_
  rw [←Real.exp_log left,←Real.exp_log tip,←Real.exp_log (by norm_num : (0:ℝ)<2),
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end Bundle

end CutOverlaps.History.Sets.Guard
