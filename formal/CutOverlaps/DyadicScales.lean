import CutOverlaps.MassPacking

/-! Two harmless shifts by two dyadic levels absorb the
diameters of doubled balls and the passage to arbitrary sets.
No comparison constant depends on the level. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CutOverlaps.Ball
open Components Phase Angles

theorem period_power (n : ℕ) (d : ℝ) :
    (period n)^d = tolerance ((n:ℝ)*d) := by
  rw [period,tolerance,tolerance,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),neg_mul]

theorem period_double (n : ℕ) : 2*period (n+1) = period n := by
  rw [period_add,show period 1 = 1/2 by rw [period,tolerance_nat]; norm_num]
  ring

theorem period_four (n : ℕ) : 2*(2*period (n+2)) = period n := by
  rw [period_double (n+1),period_double]

theorem periods_zero : Tendsto period atTop (𝓝 0) := by
  simp only [show period = fun n : ℕ => (1/2:ℝ)^n from funext tolerance_nat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem diameter_double {X : Type*} [MetricSpace X] (x : X) (n : ℕ) :
    Metric.ediam (Metric.ball x (2*period (n+2))) ≤ ENNReal.ofReal (period n) := by
  refine Metric.ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h := Metric.mem_ball.mp hz
  rw [dist_comm] at h
  linarith only [dist_triangle y x z,Metric.mem_ball.mp hy,h,period_four n]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {D d : ℝ} {x : X}

theorem Dyadic.tiny (h : Dyadic μ D x) (below : d < D) :
    ∀ᶠ n : ℕ in atTop, μ.real (Metric.ball x (period n)) ≤ (period (n+2))^d := by
  obtain ⟨u,low,high⟩ := exists_between below
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*d/(u-d)))
  filter_upwards [h.2.eventually (lt_mem_nhds high),big,eventually_gt_atTop 0] with n near room pos
  rw [period_power,←order (h.1 n) (tolerance_pos _),bits_tolerance,Nat.cast_add,Nat.cast_ofNat]
  linarith only [(lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp near,
    (div_le_iff₀ (sub_pos.mpr low)).mp room]

theorem Dyadic.heavy (h : Dyadic μ D x) (above : D < d) :
    ∀ᶠ n : ℕ in atTop, (period n)^d ≤ μ.real (Metric.ball x (period (n+2))) := by
  obtain ⟨u,low,high⟩ := exists_between above
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*u/(d-u)))
  obtain ⟨N,all⟩ := eventually_atTop.1 (h.2.eventually (gt_mem_nhds low))
  filter_upwards [big,eventually_ge_atTop N] with n room large
  have q := (div_lt_iff₀ (by positivity : (0:ℝ) < (n+2:ℕ))).mp (all (n+2) (by omega))
  rw [Nat.cast_add,Nat.cast_ofNat] at q
  rw [period_power,←order (tolerance_pos _) (h.1 (n+2)),bits_tolerance]
  linarith only [q,(div_le_iff₀ (sub_pos.mpr high)).mp room]

end CutOverlaps.Ball
