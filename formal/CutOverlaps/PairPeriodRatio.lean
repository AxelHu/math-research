import CutOverlaps.PairPeriodOrder

/-! Geometric leading terms imply pairwise distinct late values.
Adjacent differences reveal the signed rate without using the
limit of the original observations. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Line.Period.Leading

variable {u : ℕ → ℝ} {t : ℝ}

theorem ratio (h : Leading u t) (nt : t ≠ 0) :
    Tendsto (fun n => u (n+1) / u n) atTop (𝓝 t) := by
  obtain ⟨a,nz,top⟩ := h
  have next := top.comp (tendsto_add_atTop_nat 1)
  have out := ((next.div top nz).mul_const t)
  rw [div_self nz,one_mul] at out
  refine out.congr' ?_
  filter_upwards [top.eventually_ne nz] with n hn
  have nonzero : u n ≠ 0 := fun e => hn (by rw [e,zero_div])
  change (u (n+1)/t^(n+1))/(u n/t^n)*t = _
  rw [pow_succ]
  field_simp

theorem adjacent (h : Leading u t) (nt : t ≠ 0) (small : |t| < 1) :
    Leading (fun n => u (n+1)-u n) t := by
  obtain ⟨a,nz,top⟩ := h
  have next := top.comp (tendsto_add_atTop_nat 1)
  have ne : t ≠ 1 := ((le_abs_self t).trans_lt small).ne
  have out := (next.mul_const t).sub top
  refine ⟨a*t-a,?_,out.congr' ?_⟩
  · rw [←mul_sub_one]
    exact mul_ne_zero nz (sub_ne_zero.mpr ne)
  filter_upwards with n
  change u (n+1)/t^(n+1)*t - u n/t^n = (u (n+1)-u n)/t^n
  rw [pow_succ,sub_div]
  field_simp

theorem zero (h : Leading u t) (nt : t ≠ 0) (small : |t| < 1) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨a,_,top⟩ := h
  have decay := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rwa [Real.norm_eq_abs] : ‖t‖ < 1)
  have out := top.mul decay
  rw [mul_zero] at out
  exact out.congr' (Eventually.of_forall fun n => div_mul_cancel₀ _ (pow_ne_zero n nt))

theorem strict (h : Leading u t) (nt : t ≠ 0) (small : |t| < 1) :
    ∀ᶠ n in atTop, ∀ m > n, |u m| < |u n| := by
  have ratio := (h.ratio nt).abs.eventually (gt_mem_nhds small)
  obtain ⟨a,nz,top⟩ := h
  have step : ∀ᶠ n in atTop, |u (n+1)| < |u n| := by
    filter_upwards [ratio,top.eventually_ne nz] with n lt hn
    have nonzero : u n ≠ 0 := fun e => hn (by rw [e,zero_div])
    rwa [abs_div,div_lt_one (abs_pos.mpr nonzero)] at lt
  obtain ⟨N,high⟩ := eventually_atTop.1 step
  filter_upwards [eventually_ge_atTop N] with n hn
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact high _ hn
  | succ m hm ih => exact lt_trans (high m (by omega)) ih

end CutOverlaps.Line.Period.Leading
