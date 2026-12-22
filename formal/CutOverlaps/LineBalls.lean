import CutOverlaps.LineProducts

/-!
Exact local dimension is unchanged under a bi-Lipschitz map defined
only on the set of coded points. We use the same path space for both
codings, so there is no choice of inverses on exceptional fibres.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components Dictionary Dictionary.Transfer Phase Cells

theorem scale_limit {F : ℝ → ℝ} {D C : ℝ} (pc : 0 < C)
    (hd : Tendsto (fun r : ℝ => Real.log (F r) / Real.log r) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun n : ℕ => bits (F (C * period n)) / n) atTop (𝓝 D) := by
  have small : Tendsto (fun n => C * period n) atTop (𝓝[>] 0) := by
    have lim := Ball.periods_zero.const_mul C
    rw [mul_zero] at lim
    exact tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall fun n => mul_pos pc (period_pos n)⟩
  have tiny : Tendsto (fun n : ℕ => bits C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (hd.comp small).mul (tiny.add_const 1)
  rw [zero_add,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_nhdsWithin_iff.mp small).1.eventually_lt_const zero_lt_one] with n hn hsmall
  have bn : 0 < bits (C * period n) :=
    div_pos (neg_pos.mpr (Real.log_neg (mul_pos pc (period_pos _)) hsmall)) log_two_pos
  have prod : bits (C * period n) = bits C + n := by
    rw [mul_comm,period,Angles.bits_shift _ pc,add_comm]
  have cast : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have eq : bits C / n + 1 = bits (C * period n) / n := by
    rw [prod,add_div,div_self cast]
  simp only [Function.comp_apply,Ball.ratio_logs,eq]
  rw [←mul_div_assoc,div_mul_cancel₀ _ bn.ne']

variable {Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {u : Ω → X} {v : Ω → Y}

omit [SecondCountableTopology Y] in
theorem compare_mass (mu : Measurable u) (mv : Measurable v)
    {C : ℝ} (pc : 0 < C) (lip : ∀ x y, dist (v y) (v x) ≤ C * dist (u y) (u x))
    (x : Ω) (t : ℝ) : (μ.map u).real (Metric.ball (u x) t) ≤
      (μ.map v).real (Metric.ball (v x) (C * t)) := by
  rw [measureReal_def,measureReal_def,Measure.map_apply mu Metric.isOpen_ball.measurableSet,
    Measure.map_apply mv Metric.isOpen_ball.measurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro y hy
  exact (lip x y).trans_lt (mul_lt_mul_of_pos_left hy pc)

theorem transport (mu : Measurable u) (mv : Measurable v)
    {C : ℝ} (pc : 0 < C)
    (upper : ∀ x y, dist (v y) (v x) ≤ C * dist (u y) (u x))
    (lower : ∀ x y, dist (u y) (u x) ≤ C * dist (v y) (v x))
    (support : ∀ᵐ x ∂μ, ∀ n, 0 < (μ.map u).real (Metric.ball (u x) (period n)))
    {D : ℝ} (nn : 0 ≤ D) (dim : Ball.Exact (μ.map u) D) :
    Ball.Exact (μ.map v) D := by
  letI := Measure.isProbabilityMeasure_map (μ := μ) mv.aemeasurable
  have mp : MeasurePreserving u μ (μ.map u) := ⟨mu,rfl⟩
  refine Ball.exact_of_dyadic _ _ nn ?_
  apply (ae_map_iff mv.aemeasurable (Ball.measurable_dyadic (μ.map v) D)).mpr
  filter_upwards [support,mp.quasiMeasurePreserving.ae dim] with x live lim
  let F (t : ℝ) := (μ.map u).real (Metric.ball (u x) t)
  have alive (t : ℝ) (ht : 0 < t) : 0 < F t := by
    obtain ⟨n,hn⟩ := (Ball.periods_zero.eventually_lt_const ht).exists
    exact (live n).trans_le (measureReal_mono (Metric.ball_subset_ball hn.le))
  have small (n : ℕ) : F (C⁻¹ * period n) ≤ (μ.map v).real (Metric.ball (v x) (period n)) := by
    simpa only [mul_inv_cancel_left₀ pc.ne'] using
      (compare_mass (μ := μ) mu mv pc upper x (C⁻¹ * period n))
  have pos (n : ℕ) := alive _ (mul_pos (inv_pos.mpr pc) (period_pos n))
  have vlive (n : ℕ) := (pos n).trans_le (small n)
  refine ⟨vlive,tendsto_of_tendsto_of_tendsto_of_le_of_le
    (scale_limit (F := F) pc lim) (scale_limit (F := F) (inv_pos.mpr pc) lim) ?_ ?_⟩
  · intro n
    exact div_le_div_of_nonneg_right
      (bit_order (vlive n) (compare_mass mv mu pc lower x _)) (Nat.cast_nonneg n)
  intro n
  exact div_le_div_of_nonneg_right (bit_order (pos n) (small n)) (Nat.cast_nonneg n)

namespace Frame
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ} (q : Frame f)
    (r : Realized f segment Unit) (p : Process A)

theorem exact (inv : ∀ a, MapsTo (f a) segment segment) (h : r.Intrinsic p) :
    Ball.Exact (Natural.image q.clock q.bounded p) (r.observation.ratio p) := by
  refine transport (measurable_subtype_coe.comp r.observation.on_core)
    (Natural.measurable q.clock q.bounded) q.pos ?_ ?_ ?_
    (div_nonneg h.2.1 h.1.le) h.2.2.2.2.1.pointwise
  · intro x y
    rw [q.coded inv r,q.coded inv r,metric]
    exact q.upper (r.coded _) (r.coded _)
  · intro x y
    rw [q.coded inv r,q.coded inv r,metric]
    exact q.lower (r.coded _) (r.coded _)
  filter_upwards [r.observation.balls_positive p] with x live n
  exact (r.observation.image_ball p x n).symm ▸ live n

end Frame
end CutOverlaps.Line
