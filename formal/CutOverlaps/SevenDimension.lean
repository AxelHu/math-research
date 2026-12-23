import CutOverlaps.SevenUniform

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

open History History.Sim Variation Module DistinctPressure.Pressure.Covers

/-- Any missing coordinate can be supplied at a cost of at most one
Lyapunov exponent, by choosing the other coordinate axis. -/
theorem lower (V : Submodule ℝ ℂ) : value 6 ≤ law.score ratio (move some) V := by
  by_contra! bad
  have line := Law.line (chi_pos law) cap full_score.ge bad
  have recover :
      law.rate (onQuotient ratio (move some) ⊥) ≤
        law.rate (onQuotient ratio (move some) V) + law.chi ratio := by
    rcases separated V line with h|h
    · exact (law.recover _ _ h).trans (add_le_add le_rfl ((two some law).trans (two_le law)))
    exact (law.recover _ _ h).trans (add_le_add le_rfl ((three law).trans_eq (clock law).symm))
  have cost := div_le_div_of_nonneg_right recover (chi_pos law).le
  rw [add_div,div_self (chi_pos law).ne',add_comm] at cost
  rw [←full_score,Law.score,Law.score,finrank_bot,line,Nat.cast_zero,Nat.cast_one,zero_add] at bad
  exact bad.not_ge cost

theorem exact_dimension : Result carpet (value 6) := by
  obtain ⟨_,_,d,_,res,lub⟩ := representation some small_core
  have member : value 6 ∈ values ratio (move some) := by
    refine ⟨law,ergodic,⟨⊥,full_score⟩,?_⟩
    rintro _ ⟨V,rfl⟩
    exact lower V
  have lo : ENNReal.ofReal (value 6) ≤ dimH carpet :=
    (ENNReal.ofReal_le_ofReal (lub.1 member)).trans_eq res.1.1.symm
  have up := small_core.upper (log_nonneg _ (by decide : 0 < 6)) small_zero
  exact dimensions small_core.live (log_nonneg _ (by decide))
    (le_antisymm ((dimH_le_lower carpet).trans ((lower_le_upper carpet).trans up)) lo) up

theorem obstruction [MeasurableSpace Letters] [MeasurableSingletonClass Letters]
    (p : Law Letters) : p.score ratio (move id) horizontal ≤ value 6 := by
  have below : finrank ℝ horizontal < 2 := by
    have ne : horizontal ≠ ⊤ := by
      intro e
      have h : Complex.I ∈ horizontal := by rw [e]; trivial
      exact one_ne_zero (show (1:ℝ) = 0 from h)
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
    rwa [finrank_top,Complex.finrank_real_complex] at lt
  rw [Law.score,split]
  apply add_le_add (by exact_mod_cast (show finrank ℝ horizontal ≤ 1 by omega))
  refine (div_le_div_of_nonneg_right (two id p) (chi_pos p).le).trans_eq ?_
  rw [clock]
  field_simp [three_pos.ne',(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

end CutOverlaps.Seven
