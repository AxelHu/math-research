import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Uniform doubling by translation and dilation of one finite cover
of the radius-two ball. This needs no regularity of the measured law. -/
noncomputable section
namespace MultiplicativeConvolutions.ScaledBallCover
open MeasureTheory Metric Set Finset
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

theorem scaled_ball_cover (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] :
    ∃ F : Finset V,∀ (x : V) {r : ℝ},0<r→
      ball x (2*r)⊆⋃ y∈F,ball (x+r•y) r := by
  classical
  obtain ⟨F,hF⟩ := (isCompact_closedBall (0:V) 2).elim_finite_subcover
    (fun y : V=>ball y 1) (fun _=>isOpen_ball)
    (fun x _=>Set.mem_iUnion.mpr ⟨x,mem_ball_self zero_lt_one⟩)
  refine ⟨F,fun x r hr z hz=>?_⟩
  let w : V := r⁻¹•(z-x)
  have hw : w∈closedBall (0:V) 2 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),←dist_eq_norm]
    rw [mem_ball] at hz
    rw [←div_eq_inv_mul,div_le_iff₀ hr]
    exact hz.le
  obtain ⟨y,hy,hm⟩ := Set.mem_iUnion₂.mp (hF hw)
  refine Set.mem_iUnion₂.mpr ⟨y,hy,?_⟩
  have e : z-(x+r•y)=r•(w-y) := by
    dsimp [w]
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,sub_sub]
  rw [mem_ball,dist_eq_norm,e,norm_smul,Real.norm_of_nonneg hr.le]
  rw [mem_ball,dist_eq_norm] at hm
  nlinarith only [mul_lt_mul_of_pos_left hm hr]

omit [ProperSpace V] in
theorem double_mass_from_cover [MeasurableSpace V] (μ : Measure V) (F : Finset V)
    (hF : ∀ (x : V) {r : ℝ},0<r→ball x (2*r)⊆⋃ y∈F,ball (x+r•y) r)
    {r : ℝ} (hr : 0<r) {M : ℝ≥0∞} (hμ : ∀ x,μ (ball x r)≤M) (k : ℕ) (x : V) :
    μ (ball x ((2:ℝ)^k*r))≤(F.card:ℝ≥0∞)^k*M := by
  induction k generalizing x with
  | zero => simpa using hμ x
  | succ k ih =>
    let q := (2:ℝ)^k*r
    have hq : 0<q := by dsimp [q]; positivity
    have hrq : (2:ℝ)^(k+1)*r=2*q := by dsimp [q]; rw [pow_succ]; ring
    rw [hrq]
    calc
      _ ≤ μ (⋃ y∈F,ball (x+q•y) q) := measure_mono (hF x hq)
      _ ≤ ∑ y∈F,μ (ball (x+q•y) q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _∈F,(F.card:ℝ≥0∞)^k*M := Finset.sum_le_sum (fun y _=>ih (x+q•y))
      _ = (F.card:ℝ≥0∞)^(k+1)*M := by
        rw [Finset.sum_const,nsmul_eq_mul,pow_succ]
        ac_rfl

end MultiplicativeConvolutions.ScaledBallCover
