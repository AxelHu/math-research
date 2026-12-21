import CutOverlaps.DyadicScales

/-! A uniform lower bound on small ball masses gives finite
Hausdorff measure on the set of eligible centers. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CutOverlaps.Ball
open Phase

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X} {d : ℝ}

theorem cover_charge (hd : 0 ≤ d) (n : ℕ) {t : Finset X}
    (pack : t ∈ packing E (period (n+2)))
    (heavy : ∀ x ∈ E, (period n)^d ≤ μ.real (Metric.ball x (period (n+2)))) :
    (∑ y : t, Metric.ediam (Metric.ball (y:X) (2*period (n+2))) ^ d) ≤ 1 := by
  have dis : Pairwise (fun y z : t =>
      Disjoint (Metric.ball (y:X) (period (n+2))) (Metric.ball (z:X) (period (n+2)))) :=
    fun y z ne => pack.2 y.property z.property
      (fun eq => ne (Subtype.ext eq))
  have mass : (∑ y : t, μ (Metric.ball (y:X) (period (n+2)))) ≤ 1 := by
    have m := measure_iUnion (μ := μ) (f := fun y : t => Metric.ball (y:X) (period (n+2)))
      dis (fun _ => Metric.isOpen_ball.measurableSet)
    rw [tsum_fintype] at m
    rw [←m]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  refine le_trans ?_ mass
  apply Finset.sum_le_sum
  intro y _
  refine (ENNReal.rpow_le_rpow (diameter_double (y:X) n) hd).trans ?_
  have q := ENNReal.ofReal_le_ofReal (heavy y (pack.1 y.property))
  rwa [←ENNReal.ofReal_rpow_of_pos (period_pos n),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at q

theorem heavy_cover (hd : 0 ≤ d) (N : ℕ)
    (heavy : ∀ n ≥ N, ∀ x ∈ E, (period n)^d ≤ μ.real (Metric.ball x (period (n+2)))) :
    μH[d] E ≤ 1 := by
  choose t pack cover using fun n : ℕ =>
    packing_cover (period_pos (n+N+2)) (Real.rpow_pos_of_pos (period_pos (n+N)) d)
      (heavy (n+N) (Nat.le_add_left N n))
  let U := fun n (x : t n) => Metric.ball (x:X) (2*period (n+N+2))
  have lim : Tendsto (fun n => ENNReal.ofReal (period (n+N))) atTop (𝓝 0) := by
    have h := periods_zero.comp (tendsto_add_atTop_nat N)
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp h
  have sub (n : ℕ) : E ⊆ ⋃ x, U n x := by
    intro x hx
    obtain ⟨y,hy,hit⟩ := mem_iUnion₂.mp (cover n hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hit⟩
  refine (Measure.hausdorffMeasure_le_liminf_sum d E _ lim U
    (Eventually.of_forall (fun n i => diameter_double i.val (n+N)))
    (Eventually.of_forall sub)).trans ?_
  apply liminf_le_of_frequently_le'
  exact (Eventually.of_forall (fun n => cover_charge hd (n+N) (pack n)
    (heavy _ (Nat.le_add_left _ _)))).frequently

end CutOverlaps.Ball
