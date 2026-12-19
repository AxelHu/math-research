import ConditionalPowers.BallCover
import ConditionalPowers.LabelNetGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! The cover of an affine tube truncated by a ball is counted in the dimension
of its direction, not the ambient dimension. The proof works at arbitrary real
scales and the affine plane need not meet the truncating ball itself. -/
noncomputable section
open MeasureTheory Metric Set
open scoped NNReal ENNReal
namespace ConditionalPowers.AffineTubeGrid
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def tube (A : AffineSubspace ℝ V) (r : ℝ) := {x : V | infDist x (A : Set V) ≤ r}

omit [FiniteDimensional ℝ V] in
theorem measurable_tube [MeasurableSpace V] [BorelSpace V] (A : AffineSubspace ℝ V) (r : ℝ) :
    MeasurableSet (tube A r) :=
  (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet

private theorem intrinsic_cover {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0) (hr : 0 < r) :
    ∃ D : Finset W, closedBall (0:W) R ⊆ ⋃ y ∈ D, closedBall y r ∧
      (D.card : ℝ≥0∞) ≤ ENNReal.ofReal ((1+2*R/r)^Module.finrank ℝ W) :=
  @BallCover.finite_ball_cover W _ _ _ (borel W) (@BorelSpace.mk W _ (borel W) rfl) 0 R hR r hr

theorem truncated_cover (A : AffineSubspace ℝ V) (hA : (A : Set V).Nonempty)
    (z : V) (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0) (hr : 0 < r) :
    ∃ C : Finset V,
      closedBall z R ∩ tube A r ⊆ ⋃ y ∈ C, closedBall y (3 * (r : ℝ)) ∧
      (C.card : ℝ) ≤ (1 + 2*(2*R+4*r)/r)^Module.finrank ℝ A.direction := by
  classical
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  by_cases h : (closedBall z R ∩ tube A r).Nonempty
  · obtain ⟨x₀, hx₀, ht₀⟩ := h
    obtain ⟨p, hp, hxp⟩ := (infDist_lt_iff hA).mp (show infDist x₀ (A : Set V) < 2*r by
      change infDist x₀ (A : Set V) ≤ r at ht₀; linarith)
    obtain ⟨D, hcov, hcard⟩ := intrinsic_cover (W := (A.direction : Type _))
        (2*R+4*r) (by positivity) r hr
    let f : A.direction → V := fun u => (u:V)+p
    refine ⟨D.image f, ?_, ?_⟩
    · rintro x ⟨hx, ht⟩
      obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hA).mp (show infDist x (A : Set V) < 2*r by
        change infDist x (A : Set V) ≤ r at ht; linarith)
      let u : A.direction := ⟨y-p, A.vsub_mem_direction hy hp⟩
      have hup : dist y p ≤ 2*R+4*r := by
        have hxx := dist_triangle_right x x₀ z
        have h1 := dist_triangle_left y x₀ x
        have h2 := dist_triangle y x₀ p
        linarith [mem_closedBall.mp hx, mem_closedBall.mp hx₀]
      have hu : u ∈ closedBall (0:A.direction) (2*R+4*r) := by
        apply mem_closedBall.mpr
        change dist (y-p) (0:V) ≤ _
        simpa only [dist_zero_right,dist_eq_norm,sub_zero] using hup
      obtain ⟨w, hw, huw⟩ := Set.mem_iUnion₂.mp (hcov hu)
      have hyw : dist y (f w) ≤ r := by
        have hw' := mem_closedBall.mp huw
        rw [dist_eq_norm] at hw' ⊢
        change ‖y-p-(w:V)‖ ≤ _ at hw'
        change ‖y-((w:V)+p)‖ ≤ _
        rwa [show y - ((w:V)+p) = y-p-(w:V) by abel]
      exact Set.mem_iUnion₂.mpr ⟨f w, Finset.mem_image_of_mem f hw,
        mem_closedBall.mpr ((dist_triangle x y _).trans (by linarith))⟩
    · have hcc := ENNReal.toReal_mono (by finiteness) hcard
      have hpos : 0 ≤ (1 + 2*(2*R+4*(r:ℝ))/r)^Module.finrank ℝ A.direction := by positivity
      simpa only [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hpos] using
        le_trans (show ((D.image f).card : ℝ) ≤ D.card by exact_mod_cast Finset.card_image_le) hcc
  · refine ⟨∅, ?_, ?_⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.empty_subset _
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity

end ConditionalPowers.AffineTubeGrid
