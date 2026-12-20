import ConditionalPowers.GPCountBudget

/-! Transport a normalized length integral back to the address space.
We count only cylinders entirely contained in U. This lower bound
suffices and avoids any measurability requirement on the boundary of U. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountTransport

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget

def inner (U : Set ℂ) (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w => cell w ⊆ U

theorem mem_inner {U : Set ℂ} {n : ℕ} {w : Word n} :
    w ∈ inner U n ↔ cell w ⊆ U := by
  classical
  simp [inner]

def part (v : Circle) (U : Set ℂ) (n : ℕ) (y : ℝ) :=
  ∑ w ∈ inner U n, (Y v w).indicator (fun _ => weight n) y

theorem part_le (v : Circle) (U : Set ℂ) (n : ℕ) (y : ℝ) :
    part v U n y ≤ localBudget v U n y := by
  classical
  let F := (inner U n).filter (fun w => y ∈ Y v w)
  have sub : F ⊆ hit v y U n := by
    intro w hw
    obtain ⟨hi,z,hc,hz⟩ := Finset.mem_filter.mp hw
    exact mem_hit.mpr ⟨z,⟨⟨GPBranchCount.inside w hc,hz⟩,(mem_inner.mp hi) hc⟩,hc⟩
  have eq : part v U n y = weight n * (F.card : ℝ≥0∞) := by
    simp only [part,F,Set.indicator,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_comm (weight n)]
  rw [eq,localBudget]
  gcongr
  exact Finset.card_le_card sub

theorem whole (v : Circle) (n : ℕ) : part v univ n = budget v n := by
  have all : inner univ n = Finset.univ := by ext w; simp [mem_inner]
  rw [indicator_sum]
  funext y
  rw [part,all]

def returned (v : Circle) (U : Set ℂ) (A : Set ℝ) (n : ℕ) (x : Stream) :=
  ∑ w ∈ inner U n, (symbolic w).indicator
    (fun _ => ENNReal.ofReal (scale n) * volume (Y v w ∩ A)) x

theorem measurable_returned (v : Circle) (U : Set ℂ) (A : Set ℝ) (n : ℕ) :
    Measurable (returned v U A n) :=
  Finset.measurable_sum _ fun w _ => measurable_const.indicator (symbolic_meas w)

theorem single (v : Circle) (U : Set ℂ) (A : Set ℝ) (n : ℕ) (x : Stream)
    (inside : cell (addr n x) ⊆ U) :
    returned v U A n x = ENNReal.ofReal (scale n) * volume (Y v (addr n x) ∩ A) := by
  classical
  have pre : x ∈ symbolic (addr n x) := fun _ => rfl
  rw [returned,Finset.sum_eq_single_of_mem (addr n x) (mem_inner.mpr inside)]
  · exact Set.indicator_of_mem pre _
  intro w _ neq
  exact Set.indicator_of_notMem (show x ∉ symbolic w from fun hx =>
    neq (funext fun i => (hx i).symm)) _

theorem transport (v : Circle) (U : Set ℂ) (A : Set ℝ) (n : ℕ) :
    ∫⁻ x, returned v U A n x ∂productLaw 169 = ∫⁻ y in A, part v U n y := by
  unfold returned part
  rw [lintegral_finset_sum _ (fun w _ => measurable_const.indicator (symbolic_meas w)),
    lintegral_finset_sum _ (fun w _ => measurable_const.indicator (Y_meas v w))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_indicator (symbolic_meas w),setLIntegral_const,GaussianPins.mass,
    lintegral_indicator (Y_meas v w),setLIntegral_const,Measure.restrict_apply (Y_meas v w),
    probability_factor]
  ac_rfl

end ConditionalPowers.GPCountTransport
