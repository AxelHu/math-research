import SparseReturns.IrrationalMass
import SparseReturns.EntropyBlocks
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # A near return leaves at most two limiting letters at fixed resolution -/

open Real MeasureTheory Filter Topology TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℕ}
    {k : ℕ → ℕ} {t : ℕ → ℝ}

def leftEdge (L : ℕ) : Fin (L+1) := ⟨0,by omega⟩
def rightEdge (L : ℕ) : Fin (L+1) := ⟨L-1,by omega⟩

theorem near_edge (hL : 0 < L) {a : ℤ} {z : ℝ}
    (h : L*|z-a| < 1) :
    cell L z = leftEdge L ∨ cell L z = rightEdge L := by
  have hh := digit_bounds hL z
  rcases le_or_gt a ⌊z⌋ with he|he
  · have h₁ : (a:ℝ) ≤ ⌊z⌋ := by exact_mod_cast he
    have h₂ : Int.fract z ≤ |z-a| :=
      (sub_le_sub_left h₁ z).trans (le_abs_self _)
    have hg : digit L z < 1 := by
      unfold digit
      rw [Int.floor_lt,Int.cast_one]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) h
    left
    apply Fin.ext
    simp only [cell, leftEdge]
    omega
  · have h₁ : (⌊z⌋:ℝ)+1 ≤ a := by exact_mod_cast (show ⌊z⌋+1 ≤ a by omega)
    have h₂ : 1-Int.fract z ≤ |z-a| := by
      unfold Int.fract
      linarith [neg_le_abs (z-(a:ℝ))]
    have h₃ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) h
    have hg : (L:ℤ)-1 ≤ digit L z := by
      unfold digit
      rw [Int.le_floor,Int.cast_sub,Int.cast_one,Int.cast_natCast]
      linarith
    right
    apply Fin.ext
    simp only [cell,rightEdge]
    omega

theorem small_letter (hL : 0 < L) (ht : Tendsto t atTop atTop)
    (hc : Tendsto (fun j => μ.real (gridNear (t j) (k j))) atTop (𝓝 1))
    {a : Fin (L+1)} (ha : a ≠ leftEdge L) (ha' : a ≠ rightEdge L) :
    Tendsto (fun j => mass μ (fun x => cell L ((k j:ℝ)*x)) a) atTop (𝓝 0) := by
  have hδ : Tendsto (fun j => L*exp (-5*exp (t j))) atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_exp_atTop.comp ht).const_mul_atTop (by norm_num : (0:ℝ)<5))).const_mul (L:ℝ)
    simpa [Function.comp_def] using h
  have h₁ := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
  have he : Tendsto (fun j => 1 - μ.real (gridNear (t j) (k j))) atTop (𝓝 0) := by
    simpa using h₁.sub hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun _ => mass_nonneg _ _ _)) ?_
  filter_upwards [hδ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with j hj
  rw [← probReal_univ (μ:=μ), ← measureReal_compl (gridNear_measurable _ _)]
  refine measureReal_mono ?_
  rintro x hx ⟨z,hz⟩
  change cell L ((k j:ℝ)*x) = a at hx
  have hu := near_edge hL (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) hj)
  rw [hx] at hu
  exact hu.elim ha ha'

theorem small_scaled_entropy (hL : 0 < L) (ht : Tendsto t atTop atTop)
    (hc : Tendsto (fun j => μ.real (gridNear (t j) (k j))) atTop (𝓝 1)) :
    ∀ᶠ j in atTop, entropy μ (fun x => cell L ((k j:ℝ)*x)) ≤ 3 := by
  let p := fun j => mass μ (fun x => cell L ((k j:ℝ)*x))
  let w := fun a : Fin (L+1) => (if a = leftEdge L then (1:ℝ) else 0) +
    (if a = rightEdge L then (1:ℝ) else 0) + 1/((L:ℝ)+1)
  have hs : ∑ a, w a = 3 := by
    simp only [w, Finset.sum_add_distrib]
    simp
    field_simp
    ring
  have hu : ∀ᶠ j in atTop, ∀ a : Fin (L+1), p j a * (-log (p j a)) ≤ w a := by
    rw [eventually_all]
    intro a
    by_cases hh : a = leftEdge L ∨ a = rightEdge L
    · refine Eventually.of_forall fun j => ?_
      have hm : 0 ≤ p j a := mass_nonneg _ _ _
      have hb := gibbs_term hm (by norm_num : (0:ℝ) ≤ 1) (fun _ => by norm_num)
      simp only [log_one,neg_zero,mul_zero,zero_add] at hb
      have hh' : (1:ℝ) ≤ w a := by
        unfold w
        rcases hh with hh|hh
        · rw [if_pos hh]
          split <;> linarith [show (0:ℝ) ≤ 1/((L:ℝ)+1) by positivity]
        · rw [if_pos hh]
          split <;> linarith [show (0:ℝ) ≤ 1/((L:ℝ)+1) by positivity]
      linarith
    · push Not at hh
      have hv : Tendsto (fun j => p j a * (-log (p j a))) atTop (𝓝 0) := by
        have hd := (Real.continuous_mul_log.tendsto 0).comp
          (small_letter hL ht hc hh.1 hh.2)
        simpa [p,Function.comp_def] using hd.neg
      exact (hv.eventually (gt_mem_nhds (show 0 < w a by
        simp only [w,if_neg hh.1,if_neg hh.2,zero_add]
        positivity))).mono (fun _ h => h.le)
  filter_upwards [hu] with j hj
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hj a)).trans hs.le

end
end SparseReturns
