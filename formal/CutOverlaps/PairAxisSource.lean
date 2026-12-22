import CutOverlaps.PairAxisLabels

/-! The midpoint supplies an initial point in the
common domain. The real and complex coded laws then differ
only by the isometric embedding ℝ → ℂ. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve.AxisModel
open Components History

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {U : Set ℂ} {f : A → ℂ → ℂ} (m : AxisModel U f)
    {o : ℂ} (u : Coding U f o)

include u in
theorem point (w : Path A) : codingPoint f o w = ((Line.point m.line w:ℝ):ℂ) := by
  obtain ⟨r,_,_⟩ := Realized.unit_intrinsic m.interval.forward m.interval.analytic m.interval.slope
  have on : (1/2:ℝ) ∈ Line.segment := by norm_num [Line.segment,mem_Icc]
  have limit := Line.prefix_limit r _ on w
  have trueLimit : Tendsto (fun n => composeMaps m.line n w (1/2))
      atTop (𝓝 (Line.point m.line w)) := by
    rw [Line.point_eq r]
    exact limit
  apply tendsto_nhds_unique (u.limit _ m.midpoint w)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp trueLimit).congr'
    (Eventually.of_forall fun n => (m.identity n w m.midpoint).symm)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
include u in
theorem exponent (p : Process A) : originalExponent f o p = Line.exponent m.line p := by
  unfold originalExponent Line.exponent originalSpeed
  have slope (x : Path A) :
      deriv (f (x 0)) (codingPoint f o (shift 1 x)) = (m.a (x 0):ℂ) :=
    m.complex_slope _ (u.mem _)
  simp only [slope,m.slope,Complex.norm_real,Real.norm_eq_abs]

include m in
theorem source (p : Process A) (hp : p.Positive) : SourceConclusion U f p 1 := by
  intro z hz
  obtain ⟨v⟩ := coding m.family hz
  have result : Line.Conclusion m.line p := Line.affine m.a m.b m.inv m.size p hp
  obtain ⟨_,meas,pos,R,rate,dim⟩ := result
  rw [m.exponent v]
  refine ⟨v.limit,v.meas,v.mem,pos,R,?_,?_⟩
  · rw [m.labels]
    exact rate
  have nonneg : 0 ≤ R := ge_of_tendsto rate (Eventually.of_forall fun _ =>
    div_nonneg (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _))
  refine transport meas v.meas zero_lt_one ?_ ?_
    (le_min zero_le_one (div_nonneg nonneg pos.le)) dim.pointwise
  all_goals
    intro x y
    rw [m.point v,m.point v,Complex.isometry_ofReal.dist_eq,one_mul]

end CutOverlaps.Curve.AxisModel