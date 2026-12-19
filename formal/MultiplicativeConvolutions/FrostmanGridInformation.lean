import MultiplicativeConvolutions.ScalarEntropyDimension
import MultiplicativeConvolutions.CompactSubsystemDimension

/-! A real Frostman small-ball bound, with its genuine finite constant, gives the corresponding lower information dimension of the unbounded integer grid. No exact-dimensionality or separation theorem is assumed. -/
noncomputable section
namespace MultiplicativeConvolutions.FrostmanGridInformation
open MeasureTheory Set Filter Metric
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.FiniteEntropyChain
open scoped Classical ENNReal
theorem clipped_actual (ν : Measure ℝ) (B : ℕ) (hB : ∀ᵐ (x : ℝ) ∂ν,|x|≤(B:ℝ)) (t : ℝ) :
    ∀ᵐ x ∂ν,(scalarGrid B t x).val=⌊Real.exp t*x⌋ := by
  filter_upwards [hB] with x hx
  apply clipCoordinate_of_mem
  have h : |Real.exp t*x|≤(radius B t:ℝ):=by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp t*(B:ℝ):=mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ ≤ 2*Real.exp t*(B:ℝ):=by nlinarith only [mul_nonneg (Real.exp_pos t).le (Nat.cast_nonneg (α:=ℝ) B)]
      _ ≤ _:=radius_bound B t
  exact ⟨Int.le_floor.mpr (by exact_mod_cast (abs_le.mp h).1),
    (Int.floor_le_floor (show Real.exp t*x≤((radius B t:ℤ):ℝ) by exact_mod_cast (abs_le.mp h).2)).trans_eq (by simp)⟩

theorem actual_grid_cell (ν : Measure ℝ) (B : ℕ) (hB : ∀ᵐ (x : ℝ) ∂ν,|x|≤(B:ℝ))
    (t : ℝ) (z : GridCoordinate (radius B t)) :
    ν ((scalarGrid B t) ⁻¹' {z}) ≤ ν (closedBall ((z.val:ℝ)/Real.exp t) (Real.exp (-t))) := by
  apply measure_mono_ae
  filter_upwards [clipped_actual ν B hB t] with x hx
  intro hz
  change scalarGrid B t x=z at hz
  rw [hz] at hx
  have hlo : (z.val:ℝ)≤Real.exp t*x:=by rw [hx]; exact Int.floor_le _
  have hhi : Real.exp t*x<(z.val:ℝ)+1:=by rw [hx]; exact Int.lt_floor_add_one _
  change x∈closedBall ((z.val:ℝ)/Real.exp t) (Real.exp (-t))
  rw [mem_closedBall,Real.dist_eq,abs_le,Real.exp_neg]
  constructor
  · have h:= (div_le_iff₀ (Real.exp_pos t)).mpr (by linarith : (z.val:ℝ)≤x*Real.exp t)
    linarith [inv_nonneg.mpr (Real.exp_pos t).le]
  · rw [sub_le_iff_le_add,←one_div,←add_div,le_div_iff₀ (Real.exp_pos t)]
    linarith

theorem entropy_floor (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℕ)
    (hB : ∀ᵐ (x : ℝ) ∂ν,|x|≤(B:ℝ)) (s K t : ℝ) (hK : 0<K)
    (hball : ∀ x,ν (closedBall x (Real.exp (-t)))≤ENNReal.ofReal (K*Real.exp (-t*s))) :
    t*s-Real.log K≤ integerEntropy ν t := by
  let w:=obsWeight ν (scalarGrid B t)
  have hm : Measurable (scalarGrid B t):=(measurable_of_countable (clipCoordinate _)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have hw (z : GridCoordinate (radius B t)) : w z≤K*Real.exp (-t*s):=by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((actual_grid_cell ν B hB t z).trans (hball _))).trans
    exact (ENNReal.toReal_ofReal (mul_nonneg hK.le (Real.exp_pos _).le)).le
  have hsum:=obsWeight_sum ν _ hm
  rw [true_marginal_grid ν B hB t]
  change _≤∑ z,entropyTerm (w z)
  have hc (z : GridCoordinate (radius B t)) : w z*(t*s-Real.log K)≤entropyTerm (w z):=by
    by_cases hz : w z=0
    · simp [hz,entropyTerm]
    have hp : 0<w z:=lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    have ha:=Real.log_le_log hp (hw z)
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne',Real.log_exp] at ha
    have hh:=mul_le_mul_of_nonneg_left (show t*s-Real.log K≤ -Real.log (w z) by linarith) hp.le
    simpa only [mul_neg,neg_mul,entropyTerm] using hh
  calc
    _ = (∑ z,w z)*(t*s-Real.log K):=by rw [show ∑ z,w z=1 from hsum,one_mul]
    _ = _:= Finset.sum_mul ..
    _ ≤ _:=Finset.sum_le_sum (fun z _=>hc z)

theorem frostman_information (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℕ)
    (hB : ∀ᵐ (x : ℝ) ∂ν,|x|≤(B:ℝ)) (s : ℝ) {R : ℝ} (hR : 0<R) {D : ℝ≥0∞} (hD : D≠⊤)
    (hball : ∀ x r,0<r → r≤R → ν (closedBall x r)≤D*ENNReal.ofReal (r^s)) :
    s≤lowerDimension ν := by
  let K:=max 1 D.toReal
  have hK : 0<K:=one_pos.trans_le (le_max_left _ _)
  have hDK : D≤ENNReal.ofReal K:=by
    rw [←ENNReal.ofReal_toReal hD]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hLo : ∀ᶠ t : ℝ in atTop,t*s-Real.log K≤ integerEntropy ν t:=by
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hR] with t ht
    apply entropy_floor ν B hB s K t hK
    intro x
    refine (hball x _ (Real.exp_pos _) ht.le).trans ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,ENNReal.ofReal_mul hK.le]
    exact mul_le_mul_left hDK _
  have hU : atTop.IsCoboundedUnder (· ≥ ·) (fun t : ℝ=>integerEntropy ν t/t):=by
    apply isCoboundedUnder_ge_of_eventually_le _ (x:=1+|Real.log (4*(B:ℝ)+3)|)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [true_marginal_grid ν B hB t,div_le_iff₀ (by linarith : 0<t)]
    have h:=marginal_upper ν B (by linarith : 0≤t)
    nlinarith only [h,le_abs_self (Real.log (4*(B:ℝ)+3)),mul_nonneg (abs_nonneg (Real.log (4*(B:ℝ)+3))) (sub_nonneg.mpr ht)]
  apply le_of_forall_lt_imp_le_of_dense
  intro u hu
  apply le_liminf_of_le hU
  filter_upwards [hLo,eventually_gt_atTop (Real.log K/(s-u)),eventually_gt_atTop (0:ℝ)] with t ht hss hpos
  have ha:=(div_lt_iff₀ (sub_pos.mpr hu)).mp hss
  apply (le_div_iff₀ hpos).mpr
  linarith only [ht,ha]
end MultiplicativeConvolutions.FrostmanGridInformation
