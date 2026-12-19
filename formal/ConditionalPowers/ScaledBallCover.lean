import ConditionalPowers.SourceExponentChoice
import Mathlib.Tactic
noncomputable section
open Real Set Metric MeasureTheory Finset
namespace ConditionalPowers.ScaledBallCover
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]

/-- A net at unit scale works at every scale and for every center. -/
theorem cover (ρ:ℝ) : ∃ S:Finset Y, ∀ (y:Y) (a:ℝ) (_:0<a),
    closedBall y (ρ*a) ⊆ ⋃ q∈S, closedBall (y+a • q) a := by
  classical
  obtain ⟨S,_,H⟩ := SourceExponentChoice.net (closedBall (0:Y) ρ) (isCompact_closedBall _ _) 1 zero_lt_one
  refine ⟨S,?_⟩
  intro y a ha z hz
  let v:=a⁻¹ • (z-y)
  have h : ‖z-y‖≤ρ*a := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have hv : v∈closedBall 0 ρ := by
    simp only [Metric.mem_closedBall,dist_zero_right,v,norm_smul_of_nonneg (inv_nonneg.mpr ha.le)]
    simpa only [←div_eq_inv_mul] using (div_le_iff₀ ha).mpr h
  obtain ⟨q,hq,hv'⟩:=H v hv
  refine Set.mem_iUnion₂.mpr ⟨q,hq,?_⟩
  rw [Metric.mem_closedBall,dist_eq_norm]
  have hdiff : z-(y+a • q)=a • (v-q) := by
    dsimp only [v];rw [smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul];abel
  rw [hdiff,norm_smul_of_nonneg ha.le,norm_sub_rev]
  exact mul_le_of_le_one_right ha.le hv'

theorem mass [MeasurableSpace Y] (ρ:ℝ) :
    ∃ N:ℕ, ∀ (μ:Measure Y) [IsFiniteMeasure μ] (a C:ℝ) (_:0<a),
      (∀ y:Y,μ.real (closedBall y a)≤C) → ∀ y:Y,μ.real (closedBall y (ρ*a))≤(N:ℝ)*C := by
  classical
  obtain ⟨S,hS⟩:=cover (Y:=Y) ρ
  refine ⟨S.card,?_⟩
  intro μ _ a C ha H y
  exact (measureReal_mono (μ:=μ) (hS y a ha) (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le S _).trans
    ((Finset.sum_le_sum (fun q (_:q∈S)=>H (y+a • q))).trans_eq (by simp)))
def count [MeasurableSpace Y] (ρ:ℝ) : ℕ := Classical.choose (mass (Y:=Y) ρ)
theorem count_bound [MeasurableSpace Y] (ρ:ℝ) (μ:Measure Y) [IsFiniteMeasure μ] {a C:ℝ} (ha:0<a)
    (H:∀ y:Y,μ.real (closedBall y a)≤C) (y:Y) :
    μ.real (closedBall y (ρ*a))≤(count (Y:=Y) ρ:ℝ)*C := (Classical.choose_spec (mass (Y:=Y) ρ)) μ a C ha H y
#print axioms mass
end ConditionalPowers.ScaledBallCover
