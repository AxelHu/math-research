import CutOverlaps.PastCheaper

/-! Invert a true prefix at a projected grid cell. The integer
level is rounded down. This accounts for the factor two in the
inverse diameter bound. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K]
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

theorem split_code (n : ℕ) (x : Path A) :
    Natural.code r norm x = Natural.B s c n x +
      (multiply s n x).act (Natural.code r norm (shift n x)) := by
  have high : Tendsto (fun i : ℕ => n+i) atTop atTop :=
    tendsto_atTop.2 fun t => (eventually_ge_atTop t).mono fun i hi => hi.trans (by omega)
  apply tendsto_nhds_unique ((Natural.tends r norm x).comp high)
  apply (tendsto_const_nhds.add ((multiply s n x).continuous.continuousAt.tendsto.comp
    (Natural.tends r norm (shift n x)))).congr
  intro i
  simp only [Function.comp_apply,Natural.B,Affine.split,RatioMark.act_word]

theorem lower_scale (n : ℕ) (x : Path A) :
    1 ≤ (2:ℝ)^(Natural.L s n x+1) * (multiply s n x).ratio := by
  have b : period (Natural.L s n x + 1) ≤ (multiply s n x).ratio := by
    apply (Ball.order (period_pos _) (multiply s n x).pos).mp
    rw [period,Angles.bits_tolerance,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  exact (TestGeometry.cancel_period _).symm.le.trans
    (mul_le_mul_of_nonneg_left b (by positivity))

include r in
theorem level_order {i n : ℕ} (le : i ≤ n) (x : Path A) :
    Natural.L s i x ≤ Natural.L s n x := by
  rw [Natural.floor,Natural.floor]
  apply Nat.floor_mono
  unfold Lags.time
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
    (fun j _ _ => r.positive.le.trans (r.lower _))

theorem view_pull {j k d : ℕ} {x y : Path A} (u : Space K)
    (same : block 0 j x = block 0 j y)
    (fine : Natural.L s j y + d ≤ k)
    (cell : x ∈ projectedCell r norm k u y) :
    (2:ℝ)^d * dist
      (project ((multiply s j y).unitaryPart.symm u) (Natural.code r norm (shift j x)))
      (project ((multiply s j y).unitaryPart.symm u) (Natural.code r norm (shift j y))) ≤
      2 * extent K := by
  have diff : Natural.code r norm x - Natural.code r norm y =
      (2:ℝ)^0 • (multiply s j y).act
        (Natural.code r norm (shift j x) - Natural.code r norm (shift j y)) := by
    rw [split_code r norm j x,split_code r norm j y,Natural.same_translation same,
      multiply_depends s _ same,pow_zero,one_smul,map_sub,add_sub_add_left_eq_sub]
  have b : (2:ℝ)^k * dist (project u (Natural.code r norm x))
      (project u (Natural.code r norm y)) ≤ extent K :=
    (Natural.grid K).small _ _ _ cell
  rw [project_distance _ _ _ _ _ u 0 diff,pow_zero,one_mul,←mul_assoc] at b
  have low : (2:ℝ)^d ≤ 2 * ((2:ℝ)^k * (multiply s j y).ratio) := by
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show d+(Natural.L s j y+1) ≤ k+1 by omega)) (multiply s j y).pos.le
    rw [pow_add,pow_succ _ k,mul_assoc] at e
    linarith only [e,mul_le_mul_of_nonneg_left (lower_scale (s := s) j y)
      (show 0 ≤ (2:ℝ)^d by positivity)]
  refine (mul_le_mul_of_nonneg_right low dist_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

end CutOverlaps.Dictionary.Past
