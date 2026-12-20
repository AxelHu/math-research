import RankTwoDynamics.TieOrbit

/-! Exact two-atom orbits, including unequal masses. The difference
is conserved, so no choice of a pointwise limit is needed. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {x y : X}

include op in
theorem pair_exact (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hc : (x,y) ∈ crossings X) (hs : internal D μ = point μ x + point μ y) :
    prob μ = 2*point μ x*point μ y := by
  have hu := diagonal_bound D op μ hd h hc
  rw [hs] at hu
  exact le_antisymm (by linarith only [hu]) (pair_lower D μ (D.measurable_crossings op hd) hd hc)

theorem pair_orbit (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hc : (x,y) ∈ crossings X) (hs : internal D μ = point μ x + point μ y) (n : ℕ) :
    let ξ := op.iterate μ n
    internal D ξ = point ξ x + point ξ y ∧
    point ξ x - point ξ y = point μ x - point μ y := by
  induction n with
  | zero => exact ⟨hs, rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    rw [op.iterate_succ, internal_step _ D op hd h, pair_exact _ D op hd h hc ih.1,
      point_step _ D op hd h (data D h hc).1, point_step _ D op hd h (data D h hc).2.1, ih.1]
    constructor
    · ring
    linarith only [ih.2]

theorem pair_tail (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hc : (x,y) ∈ crossings X) (hs : internal D μ = point μ x + point μ y)
    (ho : point μ y ≤ point μ x) (n : ℕ) :
    op.remaining μ n = 2*point (op.iterate μ n) y := by
  let d := point μ x - point μ y
  have hu : Tendsto (fun i => Real.sqrt (d^2+2*op.crossingProbability μ i)) atTop (𝓝 d) := by
    have hv := (((D.summable_crossing op μ hd).tendsto_atTop_zero.const_mul (2:ℝ)).const_add
      (d^2)).sqrt
    have hd' : 0 ≤ d := sub_nonneg.mpr ho
    simpa only [mul_zero, add_zero, Real.sqrt_sq hd'] using hv
  have hr : Tendsto (fun i => internal D (op.iterate μ i)) atTop (𝓝 d) := by
    refine hu.congr' (Eventually.of_forall ?_)
    intro i
    have hi := pair_orbit μ D op hd h hc hs i
    have he : d^2+2*op.crossingProbability μ i = internal D (op.iterate μ i)^2 := by
      change (point μ x - point μ y)^2+2*prob (op.iterate μ i) = _
      rw [← hi.2, pair_exact _ D op hd h hc hi.1, hi.1]
      ring
    rw [he, Real.sqrt_sq (internal_nonneg D _)]
  have hn := pair_orbit μ D op hd h hc hs n
  rw [tail_from_limit μ D op hd h hr, hn.1]
  unfold d
  linarith only [hn.2]

end LinearRate.RankTwo
