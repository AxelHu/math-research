import ConditionalPowers.WindowLayer
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.WindowIteration
open TubeGridLabels WindowCell WindowLayer

def scale (M : ℝ) (i : ℕ) : ℝ := M^(2^i : ℕ)
@[simp] theorem scale_zero (M : ℝ) : scale M 0 = M := by simp [scale]
theorem scale_succ (M : ℝ) (i : ℕ) : scale M (i+1) = (scale M i)^2 := by
  simp only [scale, Nat.pow_succ, pow_mul]
theorem scale_ge_one {M : ℝ} (h : 1 ≤ M) (i : ℕ) : 1 ≤ scale M i := one_le_pow₀ h

theorem iterate {b d : ℕ} (μ : Measure (E b)) [IsProbabilityMeasure μ]
    (M α : ℝ) (hM : 1 ≤ M) (S : Set (E b)) (hS : MeasurableSet S)
    (I : Finset (Key b)) (hI : ∀ x ∈ S, tag M⁻¹ x ∈ I) (L : ℕ) :
    ∃ (a : ℕ → Layer b) (B : Set (E b)) (J : Finset (Key b)),
      (∀ i < L, valid (a i) d (scale M i) α ∧ weight (a i) ≤ 1) ∧
      MeasurableSet B ∧ B ⊆ S ∧
      μ.restrict S = (∑ i ∈ Finset.range L, total (a i)) + μ.restrict B ∧
      (∀ x ∈ B, tag (scale M L)⁻¹ x ∈ J) ∧
      (J.card:ℝ) ≤ (I.card:ℝ) * ∏ i ∈ Finset.range L, (gridFactor b d * (scale M i)^((d:ℝ)+α)) := by
  classical
  induction L with
  | zero =>
    refine ⟨fun _ => ⟨∅,fun _ => 0,fun _ => 0⟩, S,I, by simp,hS,Subset.rfl,by simp,?_,by simp⟩
    simpa using hI
  | succ n ih =>
    obtain ⟨a,B,J,ha,hm,hBS,hdec,hcover,hnum⟩ := ih
    obtain ⟨an,D,K,hvalid,hweight,hmD,hDB,hdec',hK,hnK⟩ :=
      step (d:=d) μ (scale M n) α (scale_ge_one hM n) B hm J hcover
    let f := Function.update a n an
    have hnew : f n = an := Function.update_self ..
    have hold {i} (hi : i<n) : f i = a i := Function.update_of_ne hi.ne ..
    refine ⟨f,D,K,?_,hmD,hDB.trans hBS,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [hold hi]; exact ha _ hi
      · rw [hnew]; exact ⟨hvalid,hweight⟩
    · rw [Finset.sum_range_succ,hnew, Finset.sum_congr rfl (fun i hi =>
        congrArg total (hold (Finset.mem_range.mp hi))),hdec,hdec',add_assoc]
    · simpa only [scale_succ] using hK
    · rw [Finset.prod_range_succ,← mul_assoc]
      exact hnK.trans (mul_le_mul_of_nonneg_right hnum (mul_nonneg (gridFactor_nonneg _ _)
        (Real.rpow_nonneg (le_trans zero_le_one (scale_ge_one hM n)) _)))

end ConditionalPowers.WindowIteration
