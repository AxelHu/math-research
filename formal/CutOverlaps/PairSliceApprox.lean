import CutOverlaps.PairSliceIntegral
import CutOverlaps.PairSliceQuantize
import CutOverlaps.MomentBound
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Diagonal finite readings. At each prescribed level they can
retain a given coarse reading. Almost surely all large levels
approximate the true conditional surprise to within one bit. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.Slice
open Cells

variable {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Z}
    (mY : Measurable Y)

def trueFee (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Z) (G : Cells Ω) (x : Ω) :=
  bits ((posterior μ Y (Y x)).real (G.atPoint x))

theorem approximate (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Cells Ω) (R : Cells Z) :
    ∃ S : ℕ → Cells Z, (∀ n, (S n).refines R) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => score μ univ G ((S n).read mY) x)
        atTop (𝓝 (trueFee μ Y G x)) := by
  choose S refines close using quantum μ Y G R
  refine ⟨S,refines,?_⟩
  filter_upwards [live mY G,ae_all_iff.mpr (fun n => Angles.live_ae μ ((S n).read mY)),
    ae_all_iff.mpr (fun n => Angles.live_ae μ (((S n).read mY).pair G))] with x h pos joint
  have lim : Tendsto (fun n => chance μ G ((S n).read mY) x) atTop
      (𝓝 ((posterior μ Y (Y x)).real (G.atPoint x))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) ?_
    intro n
    dsimp only
    rw [Real.dist_eq]
    exact conditional_close mY G (S n) (pos n) (fun z hz => close n _ z hz x)
  simp_rw [fun n => score_chance μ G ((S n).read mY) (joint n)]
  exact (lim.log h.ne').neg.div_const _

theorem diagonal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → Cells Ω) (R : ℕ → Cells Z) :
    ∃ S : ℕ → Cells Z, (∀ n, (S n).refines (R n)) ∧
      ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
        |score μ univ (G n) ((S n).read mY) x - trueFee μ Y (G n) x| ≤ 1 := by
  choose A refines lim using fun n => approximate mY μ (G n) (R n)
  let F := fun n j => score μ univ (G n) ((A n j).read mY)
  let bad := fun n j => {x | 1 ≤ dist (F n j x) (trueFee μ Y (G n) x)}
  have cost (n : ℕ) : ∃ j, μ.real (bad n j) ≤ (1/2:ℝ)^n := by
    have t := tendstoInMeasure_of_tendsto_ae
      (fun j => (score_integrable μ univ (G n) ((A n j).read mY)).aestronglyMeasurable)
      (lim n)
    have tc := (tendstoInMeasure_iff_dist.mp t) 1 one_pos
    have zero : Tendsto (fun j => μ.real (bad n j)) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal (by simp)).comp tc
    exact (zero.eventually_le_const (show (0:ℝ) < (1/2:ℝ)^n by positivity)).exists
  choose j small using cost
  refine ⟨fun n => A n (j n),fun n => refines n _,?_⟩
  filter_upwards [geometric_exception (μ := μ) (E := fun n => bad n (j n))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Eventually.of_forall small)] with x hx
  filter_upwards [hx] with n h
  exact (Real.dist_eq _ _).symm.trans_le (not_le.mp h).le


end CutOverlaps.Slice
