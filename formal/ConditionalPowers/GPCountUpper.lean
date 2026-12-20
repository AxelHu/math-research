import ConditionalPowers.GPCountBudget

/-! The mass of every contributing symbolic cylinder is counted inside
one small scalar ball. This bounds the normalized counts by the ordinary
Radon--Nikodym density at Lebesgue-almost every scalar point. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountUpper

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPRecurrentDensity

theorem Y_near (v : Circle) {n : ℕ} (w : Word n) {y : ℝ} (hy : y ∈ Y v w) :
    Y v w ⊆ closedBall y (r n) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,ha,rfl⟩ := hy
  apply mem_closedBall.mpr
  rw [Real.dist_eq,← difference]
  refine (projection_le v _).trans ?_
  rw [← Complex.dist_eq]
  have h := (edist_le_ediam_of_mem hz ha).trans (small w)
  rw [edist_dist] at h
  have pos : 0 < r n := mul_pos (by norm_num) (rad_pos n)
  exact (ENNReal.ofReal_le_ofReal_iff pos.le).mp h

theorem mass_bound (v : Circle) (y : ℝ) (n : ℕ) :
    (count v y univ n : ℝ≥0∞) * (169 : ℝ≥0∞)⁻¹^n ≤ sigma v (closedBall y (r n)) := by
  let U := hit v y univ n
  have disjoint : Set.PairwiseDisjoint (↑U : Set (Word n)) symbolic := by
    intro w _ z _ neq
    apply Set.disjoint_left.mpr
    intro x hx hz
    exact neq (funext fun i => (hx i).symm.trans (hz i))
  have eq := measure_biUnion_finset (μ := productLaw 169) disjoint (fun w _ => symbolic_meas w)
  simp only [GaussianPins.mass,Finset.sum_const,nsmul_eq_mul] at eq
  rw [sigma,tiny.projected_law,Measure.map_apply
    ((continuous_project v).comp tiny.code_continuous).measurable measurableSet_closedBall]
  refine eq.ge.trans (measure_mono ?_)
  intro x hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  obtain ⟨hw',hx'⟩ := mem_iUnion.mp hw
  exact Y_near v w (hit_iff.mp hw') (mem_image_of_mem _ (prefix_mem w x hx'))

theorem ball_bound (v : Circle) (y : ℝ) (n : ℕ) :
    budget v n y ≤ 50 * (sigma v (closedBall y (r n)) / volume (closedBall y (r n))) := by
  have pos : 0 < r n := mul_pos (by norm_num) (rad_pos n)
  have factor : ENNReal.ofReal (scale n) * volume (closedBall y (r n)) = 50 := by
    rw [Real.volume_closedBall,← ENNReal.ofReal_mul (scale_pos n).le]
    have eq : scale n * (2*r n) = 50 := by
      unfold r radius
      have ps := (scale_pos n).ne'
      field_simp
      ring
    rw [eq]
    norm_num
  have nz : volume (closedBall y (r n)) ≠ 0 := by
    rw [Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * r n)).ne'
  have fin : volume (closedBall y (r n)) ≠ ∞ := by
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  rw [← factor,mul_assoc,mul_comm (volume _),ENNReal.div_mul_cancel nz fin,
    budget,localBudget,probability_factor,mul_assoc,mul_comm ((169 : ℝ≥0∞)⁻¹^n)]
  gcongr
  exact mass_bound v y n

theorem upper (v : Circle) :
    ∀ᵐ y ∂volume, limsup (fun n => budget v n y) atTop ≤
      50 * (sigma v).rnDeriv volume y ∧ 50 * (sigma v).rnDeriv volume y < ∞ := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (sigma v) volume,
    Measure.rnDeriv_lt_top (sigma v) volume] with y limit finite
  have h := ENNReal.Tendsto.const_mul (limit.comp shrinks)
    (Or.inr (by norm_num : (50 : ℝ≥0∞) ≠ ∞))
  exact ⟨(limsup_le_limsup (Eventually.of_forall (ball_bound v y))).trans_eq h.limsup_eq,
    ENNReal.mul_lt_top (by norm_num) finite⟩

end ConditionalPowers.GPCountUpper
