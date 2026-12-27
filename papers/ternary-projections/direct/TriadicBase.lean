import TernaryProjections.Recovery

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Cells Dyadic Line

namespace Isolation
namespace Direct

/-! ## The actual ternary series and its integer prefixes

All estimates here use the series on the real line itself. In particular
there is no choice of ternary expansion for an observed value.
-/

def term (x : Path Digit) (j : Bit) (i : ℕ) : ℝ := (x i j:ℝ)/3^(i+1)

theorem series_control (x : Path Digit) (j : Bit) :
    Summable (term x j) ∧ |Scalar.series x j| ≤ 1 := by
  have g := (hasSum_geometric_of_lt_one (r := (1:ℝ)/3) (by norm_num) (by norm_num)).mul_left
    ((1:ℝ)/3)
  have lower (i : ℕ) : 0 ≤ term x j i := by unfold term; positivity
  have upper (i : ℕ) : term x j i ≤ (1/3:ℝ) * (1/3:ℝ)^i := by
    have h : ((x i j).val:ℝ) ≤ 1 := by
      exact_mod_cast (show col x j i ≤ 1 from Nat.le_of_lt_succ (bit_lt x j i))
    rw [← pow_succ',div_pow,one_pow]
    exact div_le_div_of_nonneg_right h (by positivity)
  have s := Summable.of_nonneg_of_le lower upper g.summable
  refine ⟨s,?_⟩
  change |∑' i, term x j i| ≤ 1
  rw [abs_of_nonneg (tsum_nonneg lower)]
  apply (s.tsum_le_tsum upper g.summable).trans
  rw [g.tsum_eq]
  norm_num

theorem series_measurable (j : Bit) : Measurable (fun x => Scalar.series x j) := by
  let u (n : ℕ) (x : Path Digit) := ∑ i ∈ Finset.range n, term x j i
  apply measurable_of_tendsto_metrizable (f := u)
  · intro n
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_of_finite (fun a : Digit => (a j:ℝ)/3^(i+1))).comp
      (measurable_pi_apply (i:ℤ))
  exact tendsto_pi_nhds.mpr fun x => (series_control x j).1.hasSum.tendsto_sum_nat

theorem series_split (x : Path Digit) (j : Bit) (n : ℕ) :
    (3:ℝ)^n * Scalar.series x j =
      (encode (col x j) n:ℝ) + Scalar.series (shift n x) j := by
  have scaled (m : ℕ) :
      (3:ℝ)^m * (∑ i ∈ Finset.range m, term x j i) = (encode (col x j) m:ℝ) := by
    induction m with
    | zero => simp [encode]
    | succ m ih =>
      rw [Finset.sum_range_succ,mul_add,term,mul_div_cancel₀ _ (by positivity),
        pow_succ',mul_assoc,ih,encode]
      simp [col]
  have tail (i : ℕ) : (3:ℝ)^n * term x j (i+n) = term (shift n x) j i := by
    have eq : (i+n:ℕ) + 1 = n + (i+1) := by omega
    simp only [term,eq,pow_add,Nat.cast_add,MobiusOverlaps.Cuts.shift]
    field_simp
  change (3:ℝ)^n * (∑' i, term x j i) = _ + ∑' i, term (shift n x) j i
  rw [← (series_control x j).1.sum_add_tsum_nat_add n,mul_add,scaled,← tsum_mul_left]
  simp only [tail]

def value (p q : ℤ) (x : Path Digit) :=
  (p:ℝ) * Scalar.series x 0 + (q:ℝ) * Scalar.series x 1

theorem value_measurable (p q : ℤ) : Measurable (value p q) :=
  (measurable_const.mul (series_measurable 0)).add (measurable_const.mul (series_measurable 1))

theorem bounded (p q : ℤ) (x : Path Digit) :
    |value p q x| ≤ (widthCost p q:ℝ) := by
  have e : (widthCost p q:ℝ) = |(p:ℝ)| + |(q:ℝ)| := by simp [widthCost]
  rw [value,e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (series_control x 0).2
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (series_control x 1).2

theorem split_value (p q : ℤ) (x : Path Digit) (n : ℕ) :
    (3:ℝ)^n * value p q x = (raw p q n x:ℝ) + value p q (shift n x) := by
  rw [value,mul_add,mul_left_comm _ (p:ℝ),mul_left_comm _ (q:ℝ),series_split,series_split]
  unfold raw value
  push_cast
  ring

def margin (p q : ℤ) : ℕ := 2 * widthCost p q + 1

theorem margin_pos (p q : ℤ) : 0 < margin p q := by unfold margin; omega

/-! ## The entropy rate and the two scales bracketing a dyadic ball -/

theorem entropy_subadditive (p q : ℤ) : Subadditive (blockCost p q) := by
  intro m n
  induction n with
  | zero => simp [empty_cost]
  | succ n ih =>
    have h := falls p q (Nat.le_add_left n m)
    unfold stepCost at h
    rw [← Nat.add_assoc]
    linarith only [h,ih]

theorem cost_nn (p q : ℤ) (k : ℕ) : 0 ≤ blockCost p q k :=
  (bitsAt_nonneg p q k k).trans (bitsAt_le p q k k)

theorem entropy_lower (p q : ℤ) : BddBelow (range (fun n : ℕ => blockCost p q n / n)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (cost_nn _ _ _) (by positivity)

def limitD (p q : ℤ) := (entropy_subadditive p q).lim / exponent

theorem rate (p q : ℤ) :
    Tendsto (fun k : ℕ => blockCost p q k / (k*exponent)) atTop (𝓝 (limitD p q)) := by
  simpa only [limitD,div_mul_eq_div_div] using
    ((entropy_subadditive p q).tendsto_lim (entropy_lower p q)).div_const exponent

theorem limitD_nn (p q : ℤ) : 0 ≤ limitD p q :=
  ge_of_tendsto (rate p q) (Eventually.of_forall fun k =>
    div_nonneg (cost_nn _ _ _) (mul_nonneg (by positivity) exponent_pos.le))

theorem block_exponent_pos {k : ℕ} (hk : 0 < k) : 0 < (k:ℝ) * exponent :=
  mul_pos (by positivity) exponent_pos

theorem residue_rate (p q : ℤ) :
    Tendsto (fun k : ℕ => residueCost p q k / (k*exponent)) atTop (𝓝 (limitD p q)) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ) * exponent) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const exponent_pos
  have low := (rate p q).sub ((tendsto_const_nhds (x := allowance p q)).div_atTop h)
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (rate p q)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (cost_upper p q k))
      (block_exponent_pos hk).le
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact div_le_div_of_nonneg_right (bitsAt_le p q k k) (block_exponent_pos hk).le

theorem limitD_le_one (p q : ℤ) : limitD p q ≤ 1 := by
  apply le_of_tendsto (residue_rate p q)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [div_le_iff₀ (block_exponent_pos hk),one_mul]
  exact residue_cap p q k

/-- The last block count for which the comparison ball still contains
the dyadic ball. -/
def depth (a d : ℝ) (n : ℕ) := ⌊((n:ℝ)+a)/d⌋₊

theorem depth_bounds {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    (depth a d n:ℝ)*d ≤ n+a ∧ n+a < ((depth a d n:ℝ)+1)*d :=
  ⟨(le_div_iff₀ hd).mp (Nat.floor_le (by positivity)),(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩

theorem depth_infty (a : ℝ) {d : ℝ} (hd : 0 < d) (b : ℕ) :
    Tendsto (fun n => depth a d n + b) atTop atTop :=
  (tendsto_add_atTop_nat b).comp (tendsto_nat_floor_atTop.comp
    ((tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop).atTop_div_const hd))

theorem depth_rate {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (b : ℕ) :
    Tendsto (fun n : ℕ => (↑(depth a d n + b : ℕ) : ℝ) / n) atTop (𝓝 (1/d)) := by
  have aux (c : ℝ) :
      Tendsto (fun n : ℕ => ((n:ℝ)+c)/(n*d)) atTop (𝓝 (1/d)) := by
    have tiny : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (1:ℝ)) |>.add tiny).div_const d
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux (a-d+b*d)) (aux (a+b*d))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    rw [div_le_div_iff₀ (mul_pos hn' hd) hn',Nat.cast_add]
    have le := mul_le_mul_of_nonneg_right (depth_bounds ha hd n).2.le hn'.le
    linarith only [le]
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [div_le_div_iff₀ hn' (mul_pos hn' hd),Nat.cast_add]
  have le := mul_le_mul_of_nonneg_right (depth_bounds ha hd n).1 hn'.le
  linarith only [le]

theorem change_scale {a d h : ℝ} (ha : 0 ≤ a) (hd : 0 < d) {f : ℕ → ℝ}
    (conv : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 h)) (b : ℕ) :
    Tendsto (fun n : ℕ => f (depth a d n + b) / n) atTop (𝓝 (h / d)) := by
  have go := depth_infty a hd b
  have lim := (conv.comp go).mul (depth_rate ha hd b)
  rw [← mul_div_assoc,mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [go.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

theorem bits_period (n : ℕ) : bits (period n) = n := by
  rw [bits,period,Components.tolerance,Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  field_simp [log_two_pos.ne']

theorem radius_order {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (le : bits v ≤ bits u) : u ≤ v := by
  rw [bits,bits,div_le_div_iff_of_pos_right log_two_pos,neg_le_neg_iff] at le
  exact (Real.log_le_log_iff hu hv).mp le


end Direct
end Isolation
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
