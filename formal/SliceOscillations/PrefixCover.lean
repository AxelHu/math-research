import SliceOscillations.Envelope
import SliceOscillations.Branches
import SliceOscillations.UpperLimits

/-! Group the fine addresses by prefix, retaining each prefix that can
contribute to the prescribed source and observation windows. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.PrefixCover

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open Envelope Branches

def active (v : Circle) (U : Set ℂ) (A : Set ℝ) (k : ℕ) : Finset (Word k) := by
  classical
  exact Finset.univ.filter fun w => (project v ⁻¹' A ∩ U ∩ cell w).Nonempty

theorem mem_active {v : Circle} {U : Set ℂ} {A : Set ℝ} {k : ℕ} {w : Word k} :
    w ∈ active v U A k ↔ (project v ⁻¹' A ∩ U ∩ cell w).Nonempty := by
  classical
  simp [active]

theorem split_sum (k n : ℕ) (f : Word (k+n) → ℝ≥0∞) :
    (∑ a, f a) = ∑ w : Word k, ∑ a : Word n, f (Fin.append w a) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Letter) k n) f,Fintype.sum_prod_type]
  rfl

theorem fine {v : Circle} {U : Set ℂ} {y : ℝ} {A : Set ℝ} (hy : y ∈ A) (k n : ℕ) :
    localBudget v U (k+n) y ≤ ∑ w ∈ active v U A k,
      weight k * budget (v * spin k) n (Branches.inverse v w y) := by
  classical
  rw [sum_terms,split_sum]
  have inactive (w : Word k) (_ : w ∈ Finset.univ) (h : w ∉ active v U A k) :
      ∑ a : Word n, term v U y (Fin.append w a) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Set.indicator_of_notMem ?_ _
    intro mem
    have hw := (hit_split (show Fin.append w a ∈ hit v y U (k+n) from mem)).1
    obtain ⟨z,⟨⟨_,hz⟩,hu⟩,hc⟩ := mem_hit.mp hw
    exact h (mem_active.mpr ⟨z,⟨(show project v z ∈ A by rw [show project v z = y from hz]; exact hy),hu⟩,hc⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (active v U A k)) inactive]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [indicator_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold term
  by_cases h : (v,y) ∈ shadow U (Fin.append w a)
  · have tail := (hit_split (show Fin.append w a ∈ hit v y U (k+n) from h)).2
    rw [Set.indicator_of_mem h,Set.indicator_of_mem tail,Branches.factor]
  rw [Set.indicator_of_notMem h]
  exact bot_le

theorem coarse {v : Circle} {U : Set ℂ} {y : ℝ} {A : Set ℝ} (hy : y ∈ A) (k : ℕ) :
    high v y U ≤ ∑ w ∈ active v U A k,
      weight k * high (v * spin k) (Branches.inverse v w y) univ := by
  let a (w : Word k) (n : ℕ) := weight k * budget (v * spin k) n (Branches.inverse v w y)
  rw [GPCountOscillation.high,UpperLimits.shift _ k]
  refine (limsup_le_limsup (Eventually.of_forall (fine (v:=v) (U:=U) hy k))).trans ?_
  refine (UpperLimits.sum (active v U A k) a).trans_eq (Finset.sum_congr rfl fun w _ => ?_)
  have pos : weight k ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (125/169 : ℝ)^k)).ne'
  exact UpperLimits.scale pos ENNReal.ofReal_ne_top
    (fun n => budget (v * spin k) n (Branches.inverse v w y))

end SliceOscillations.PrefixCover
