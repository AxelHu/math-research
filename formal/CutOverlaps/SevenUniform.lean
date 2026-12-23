import CutOverlaps.SevenProjection

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

open History History.Tail History.Sim Variation Module
variable {A J : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def coins : Measure Grid := ProbabilityTheory.uniformOn univ
instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

theorem prob (i : Grid) : coins.real {i} = 1 / 6 := by
  rw [measureReal_def,coins,ProbabilityTheory.uniformOn_univ,grid_count]
  norm_num

theorem positive (i : Grid) : 0 < coins.real {i} := by rw [prob]; norm_num

def law : Law Grid := Law.source (Line.bernoulli coins)

theorem ergodic : Ergodic (shift 1) law.μ := (Line.bernoulli coins).ergodic one_ne_zero

theorem full_rate : law.rate (onQuotient ratio (move some) ⊥) = Real.log 6 / Real.log 2 := by
  have e := (representation some small_core).1
  have h := small_free.rate coins positive
  have price : ∀ w : Path Grid, surprise coins w = Real.log 6 / Real.log 2 := by
    intro w
    simp [surprise,prob,CutOverlaps.bits,Real.log_inv]
  simp_rw [price] at h
  rw [integral_const,probReal_univ,one_smul] at h
  have blank_eq : Cells.blank (Path Grid) = Cells.trivialCells Grid := Cells.ext fun _ => Cells.blank_at _
  apply tendsto_nhds_unique (law.limit _)
  simp only [Law.cost,e,H,blank_eq,law,Law.source]
  exact h

theorem full_score : law.score ratio (move some) ⊥ = value 6 := by
  rw [Law.score,finrank_bot,Nat.cast_zero,zero_add,full_rate,clock]
  norm_num [value]
  field_simp [three_pos.ne',(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem separated (V : Submodule ℝ ℂ) (h : finrank ℝ V = 1) :
    V ⊓ horizontal = ⊥ ∨ V ⊓ vertical = ⊥ := by
  have common : horizontal ⊓ vertical = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    exact Complex.ext hz.2 hz.1
  have contained (U : Submodule ℝ ℂ) (ne : V ⊓ U ≠ ⊥) : V ≤ U := by
    have lt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr ne)
    have le := Submodule.finrank_mono (inf_le_left (a := V) (b := U))
    have e : V ⊓ U = V := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    exact e.symm.le.trans inf_le_right
  by_contra! bad
  have b := le_inf (contained horizontal bad.1) (contained vertical bad.2)
  rw [common,le_bot_iff] at b
  rw [b,finrank_bot] at h
  exact Nat.zero_ne_one h

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem chi_pos (p : Law A) : 0 < p.chi ratio := by
  rw [clock]
  exact div_pos three_pos (Real.log_pos (by norm_num))

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem two_le (p : Law A) : Real.log 2 / Real.log 2 ≤ p.chi ratio := by
  rw [clock]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by norm_num) (by norm_num)) (Real.log_pos (by norm_num)).le

theorem cap : value 6 ≤ 2 := by
  rw [split]
  have h := (div_le_one three_pos).mpr (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num))
  linarith only [h]

end CutOverlaps.Seven
