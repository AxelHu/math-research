import CutOverlaps.DyadicScales

/-! Ball upper bounds imply Hausdorff domination on each
uniform stratum. Approximating the diameter from above takes
care of sets of zero diameter as well. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CutOverlaps.Ball
open Phase

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X} {d : ℝ}

omit [BorelSpace X] in
theorem charge_near (hd : 0 ≤ d) (N : ℕ) (meas : MeasurableSet E)
    (tiny : ∀ n ≥ N, ∀ x ∈ E, μ.real (Metric.ball x (period n)) ≤ (period (n+2))^d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ S : Set X, Metric.ediam S ≤ ENNReal.ofReal r →
      μ.restrict E S ≤ (ENNReal.ofReal r)^d := by
  filter_upwards [bracket (N+1)] with r hr
  obtain ⟨pos,_,L,late,lo,hi,_,_⟩ := hr
  cases L with
  | zero => omega
  | succ L =>
    have gap : r < period L := by linarith only [hi,period_double L,period_pos (L+1)]
    intro S diam
    rw [Measure.restrict_apply' meas]
    rcases (S ∩ E).eq_empty_or_nonempty with e | ⟨x,hx⟩
    · rw [e,measure_empty]
      exact bot_le
    have cover : S ∩ E ⊆ Metric.ball x (period L) := by
      intro y hy
      have est := (Metric.edist_le_ediam_of_mem hy.1 hx.1).trans diam
      rw [edist_dist,ENNReal.ofReal_le_ofReal_iff pos.le] at est
      exact Metric.mem_ball.mpr (est.trans_lt gap)
    refine (measure_mono cover).trans ?_
    have cmp := (tiny L (by omega) x hx.2).trans
      (Real.rpow_le_rpow (period_pos (L+2)).le lo hd)
    have bound := ENNReal.ofReal_le_ofReal cmp
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ←ENNReal.ofReal_rpow_of_pos pos] at bound

theorem charge_measure (hd : 0 ≤ d) (N : ℕ) (meas : MeasurableSet E)
    (tiny : ∀ n ≥ N, ∀ x ∈ E, μ.real (Metric.ball x (period n)) ≤ (period (n+2))^d) :
    μ.restrict E ≤ μH[d] := by
  obtain ⟨a,positive,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (charge_near hd N meas tiny)
  refine Measure.le_hausdorffMeasure d (μ.restrict E) (ENNReal.ofReal (a/2))
    (ENNReal.ofReal_pos.mpr (half_pos positive)) ?_
  intro S bound
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound
  let u := (Metric.ediam S).toReal
  have below : u < a := by
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rw [ENNReal.toReal_ofReal (half_pos positive).le] at le
    exact le.trans_lt (half_lt_self positive)
  have conv : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ d)
      (𝓝[>] u) (𝓝 (Metric.ediam S ^ d)) := by
    have h := ((ENNReal.continuous_rpow_const (y := d)).comp
      ENNReal.continuous_ofReal).continuousWithinAt (s := Ioi u) (x := u)
    simpa only [ContinuousWithinAt,Function.comp_def,u,ENNReal.ofReal_toReal fin] using h
  apply ge_of_tendsto conv
  have upper : ∀ᶠ r : ℝ in 𝓝[>] u, r < a :=
    (gt_mem_nhds below).filter_mono nhdsWithin_le_nhds
  filter_upwards [upper,self_mem_nhdsWithin] with r ra ur
  change u < r at ur
  have pos : 0 < r := ENNReal.toReal_nonneg.trans_lt ur
  exact small (show r ∈ Ioo 0 a from ⟨pos,ra⟩) S
    ((ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal ur.le))

end CutOverlaps.Ball
