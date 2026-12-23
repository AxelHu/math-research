import CutOverlaps.HistoryVarOrientation

/-! Expanding places see only the first different block. Contracting
places will use the same normalization and the remaining mixed row. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

variable {t B ε : ℝ}

theorem expanding (positive : 0 < B)
    (orient : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ r.drift q v ∧ 0 < r.bias q v t) :
    ∀ᶠ x in late, ∀ w ∈ r.W x.2, ∀ u ∈ r.W x.2, v (r.gap q x w u) ≤ B := by
  apply eventually_curry_iff.mpr
  filter_upwards [orient,self_mem_nhdsWithin] with t h ht
  let ε := r.bias q v t / 4
  have pos : 0 < ε := div_pos h.2 (by norm_num)
  have eq : r.bias q v t = 4 * ε := by unfold ε;ring
  filter_upwards [r.total q v ε pos,r.pad_close q v ht ε pos,r.differences q v ε pos,
    r.cheaper pos positive] with i raw guard diff small
  intro w hw u hu
  have left := (abs_le.mp (raw w hw)).1
  have right := (abs_le.mp guard).1
  have high := diff w hw u hu
  rw [max_eq_right h.1] at high
  rw [eq] at right
  refine le_trans ?_ small
  change v ((shift q w - shift q u) / (lin q w * lin q (r.pad t i))) ≤ _
  have nz := v.pos (nonzero q w)
  have ng := v.pos (nonzero q (r.pad t i))
  rw [map_div₀,map_mul,div_le_iff₀ (mul_pos nz ng)]
  refine high.trans ?_
  rw [← Real.exp_log nz,← Real.exp_log ng,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [left,right,mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) (r.n i))]

def mild (B : ℝ) (x : Index) :=
  ∀ w ∈ r.W x.2, ∀ u ∈ r.W x.2,
    v (lin q (r.shield x)) * v (shift q w - shift q u) ≤ B/2 ∧
    v (lin q (r.shield x)) * (v (lin q w) * v (lin q (r.shield x))) ≤ 1/2

theorem contracting (positive : 0 < B)
    (orient : ∀ᶠ t in 𝓝[>] (0:ℝ), r.drift q v ≤ 0 ∧ r.bias q v t < 0) :
    ∀ᶠ x in late, r.mild q v B x := by
  apply eventually_curry_iff.mpr
  filter_upwards [orient,self_mem_nhdsWithin] with t h ht
  let ε := -r.bias q v t / 4
  have pos : 0 < ε := div_pos (neg_pos.mpr h.2) (by norm_num)
  have eq : r.bias q v t = -(4 * ε) := by unfold ε;ring
  filter_upwards [r.total q v ε pos,r.pad_close q v ht ε pos,r.differences q v ε pos,
    r.cheaper pos (half_pos positive),r.cheaper pos (by norm_num : (0:ℝ)<1/2)]
    with i raw guard diff first second
  intro w hw u hu
  have a := (abs_le.mp (raw w hw)).2
  have b := (abs_le.mp guard).2
  have high := diff w hw u hu
  rw [max_eq_left h.1,zero_add] at high
  rw [eq] at b
  have lo := mul_nonpos_of_nonpos_of_nonneg h.1 (Nat.cast_nonneg (α := ℝ) (r.n i))
  have e := mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) (r.n i))
  have nz := v.pos (nonzero q w)
  have ng := v.pos (nonzero q (r.pad t i))
  dsimp only [shield]
  constructor
  · refine (mul_le_mul_of_nonneg_left high ng.le).trans (le_trans ?_ first)
    rw [← Real.exp_log ng,←Real.exp_add,Real.exp_le_exp]
    linarith only [b,e]
  refine le_trans ?_ second
  rw [←Real.exp_log nz,← Real.exp_log ng,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [a,b,lo,e]

end Schedule

end CutOverlaps.History.Sets.Variation
