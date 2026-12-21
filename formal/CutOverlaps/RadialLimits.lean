import CutOverlaps.CodedMass

noncomputable section

/-! The logarithmic duration and its integer part
have the original Lyapunov rate almost surely. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Dictionary.Natural
open Transfer Lags

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Fintype K] {s : A → RatioMark K} (r : ClockRange s) (p : Process A)

def chi (s : A → RatioMark K) := Similarity.exponent p (fun b => (s b).ratio)

include r

theorem time_limit :
    ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => time (RatioMark.timeOf s) x n / n)
      atTop (𝓝 (chi p s)) := by
  let f (x : Path A) := RatioMark.timeOf s (x 0)
  have live : ∀ x, 0 ≤ f x := fun x => r.positive.le.trans (r.lower (x 0))
  have high : ∀ x, f x ≤ r.hi := fun x => r.upper (x 0)
  have mf : Measurable f := (measurable_of_countable (RatioMark.timeOf s)).comp (measurable_pi_apply 0)
  have it : Integrable f p.law :=
    Integrable.of_bound mf.aestronglyMeasurable r.hi
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (live x)]; exact high x)
  have e (x : Path A) (n : ℕ) : Drift.total (shift 1) f n x = time (RatioMark.timeOf s) x n := by
    simp only [Drift.path_total,f,time,shift,zero_add]
  have erg := p.ergodic (b := 1) one_ne_zero
  apply Information.almost_limit
  · intro t lt
    simpa only [e] using Drift.point_lower erg mf it high lt
  intro t gt
  simpa only [e] using Drift.point_upper erg mf it live gt

theorem clock_limit :
    ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => (L s n x:ℝ)/n) atTop (𝓝 (chi p s)) := by
  filter_upwards [time_limit r p] with x hx
  have tiny : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have lo := hx.sub tiny
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hx
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · rw [floor,←sub_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [Nat.lt_floor_add_one (time (RatioMark.timeOf s) x n)])
      (Nat.cast_nonneg n)
  rw [floor]
  have nn : 0 ≤ time (RatioMark.timeOf s) x n :=
    (mul_nonneg r.positive.le (Nat.cast_nonneg n)).trans (duration r n x).1
  exact div_le_div_of_nonneg_right (Nat.floor_le nn) (Nat.cast_nonneg n)

end CutOverlaps.Dictionary.Natural

/-! At every fixed multiple of the actual reading
mesh, exact dimension yields the expected surprise
slope. The reading levels depend on the path. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Dictionary.Natural
open Transfer Phase

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {s : A → RatioMark K} {c : A → Space K}
    {r : ClockRange s} {norm : Layout.normalized s c} {D : ℝ}

def radius (s : A → RatioMark K) (C : ℝ) (x : Path A) (n : ℕ) := C*period (L s n x)

def ballMass (r : ClockRange s) (norm : Layout.normalized s c)
    (p : Process A) (C : ℝ) (x : Path A) (n : ℕ) :=
  (image r norm p).real (Metric.ball (code r norm x) (radius s C x n))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem radius_limit (r : ClockRange s) {C : ℝ} (pos : 0 < C) (x : Path A) :
    Tendsto (radius s C x) atTop (𝓝[>] 0) := by
  have e := (Ball.periods_zero.comp (grows r x)).const_mul C
  rw [mul_zero] at e
  exact tendsto_nhdsWithin_iff.mpr ⟨e,Eventually.of_forall fun _ => mul_pos pos (period_pos _)⟩

theorem radial_price (exactDim : Ball.Exact (image r norm p) D)
    {C : ℝ} (pos : 0 < C) :
    ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => bits (ballMass r norm p C x n) / n)
      atTop (𝓝 (D*chi p s)) := by
  have mp : MeasurePreserving (code r norm) p.law (image r norm p) := ⟨measurable r norm,rfl⟩
  filter_upwards [mp.quasiMeasurePreserving.ae exactDim,clock_limit r p] with x hx hL
  have lim := hx.comp (radius_limit r pos x)
  have lg : Tendsto (fun n : ℕ => bits (radius s C x n)/n) atTop (𝓝 (chi p s)) := by
    have tiny : Tendsto (fun n : ℕ => bits C/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have a := tiny.add hL
    rw [zero_add] at a
    exact a.congr fun n => by
      rw [←add_div,radius,←show bits (period (L s n x)) = (L s n x:ℝ) from
        Angles.bits_tolerance _]
      unfold bits
      rw [Real.log_mul pos.ne' (period_pos _).ne']
      ring
  have zero := tendsto_nhdsWithin_iff.mp (radius_limit r pos x) |>.1
  refine (lim.mul lg).congr' ?_
  filter_upwards [zero.eventually_lt_const zero_lt_one] with n h
  have bp : 0 < bits (radius s C x n) :=
    div_pos (neg_pos.mpr (Real.log_neg (mul_pos pos (period_pos _)) h)) log_two_pos
  simp only [Function.comp_apply,Ball.ratio_logs,ballMass]
  rw [←mul_div_assoc,div_mul_cancel₀ _ bp.ne']

end CutOverlaps.Dictionary.Natural
