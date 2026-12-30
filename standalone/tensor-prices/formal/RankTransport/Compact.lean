module
public import RankTransport.Upper

/-!
# Existence of a finite tilt

Coordinates with error bound zero have already been forced to succeed.
All remaining parameters of an optimum can be bounded using the
reference mass at the all-zero word.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {I : Type*} [Fintype I] [DecidableEq I]

lemma response_floor (b s w : I → ℝ) (hw : 0 ≤ w)
    (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) :
    restricted b s (zeroWord I) ≤ response b s w := by
  have h := single_le_sum (f := fun x => restricted b s x * (weight w x)⁻¹)
    (fun x _ => mul_nonneg (restricted_nn b s hs hs1 x) (inv_pos.mpr (weight_pos hw x)).le)
    (mem_univ (zeroWord I))
  simpa only [response,weight_origin, inv_one, mul_one] using h

lemma objective_origin (b s : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) :
    objective b s 0 ≤ 1 := by
  have hn : (∑ x, restricted b s x) ≤ 1 := by
    refine le_trans (sum_le_sum fun x _ => ?_) (le_of_eq (binary_total s))
    unfold restricted; split
    · exact le_rfl
    exact binary_nn s hs hs1 x
  simpa [objective, response, weight, penalty, expense] using hn

def trim (b w : I → ℝ) := fun i => if b i = 0 then 0 else w i

lemma trim_eq (b s w : I → ℝ) : objective b s (trim b w) = objective b s w := by
  have hm : expense b (trim b w) = expense b w := by
    unfold expense
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold trim; split
    · rename_i h; simp [h]
    · rfl
  rw [objective, objective, hm]
  congr 1
  unfold response
  refine sum_congr rfl fun x _ => ?_
  by_cases h : allowed b x
  · have hx : weight (trim b w) x = weight w x := by
      unfold weight penalty
      congr 1
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : b i = 0
      · simp [trim,hi,h i hi,bit]
      · simp [trim,hi]
    rw [hx]
  simp [restricted,h]

lemma objective_cts (b s M : I → ℝ) :
    ContinuousOn (objective b s) (Set.Icc 0 M) := by
  have hW (x : I → Bool) : Continuous (fun w => weight w x) := by
    unfold weight penalty
    exact continuous_const.add (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul continuous_const))
  have hE : Continuous (fun w => expense b w) := by
    unfold expense
    exact continuous_const.add (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_apply i)))
  have hR : ContinuousOn (response b s) (Set.Icc 0 M) := by
    unfold response
    refine continuousOn_finsetSum _ (fun x _ => ?_)
    exact ((hW x).continuousOn.inv₀ (s := Set.Icc 0 M)
      (fun w hw => (weight_pos hw.1 x).ne')).const_mul _
  exact hE.continuousOn.mul hR

lemma cap (b s w : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i < 1) (hw : 0 ≤ w) (hj : objective b s w ≤ 1) :
    trim b w ∈ Set.Icc 0 (fun i => (restricted b s (zeroWord I) * b i)⁻¹) := by
  have hp := restricted_zero_pos b s hs1
  have hR := response_floor b s w hw hs (fun i => (hs1 i).le)
  constructor
  · intro i
    by_cases h : b i = 0 <;> simp [trim,h,show 0 ≤ w i from hw i]
  intro i
  by_cases h : b i = 0
  · simp [trim,h]
  have hi := (hb i).lt_of_ne (Ne.symm h)
  simp only [trim,ite_eq_right h]
  rw [← one_div, le_div_iff₀ (mul_pos hp hi)]
  have he : b i * w i ≤ expense b w := by
    have hsum := single_le_sum (f := fun j => b j * w j)
      (fun j _ => mul_nonneg (hb j) (hw j)) (mem_univ i)
    unfold expense
    linarith
  refine le_trans (le_of_eq ?_) ((mul_le_mul he hR hp.le (expense_pos hb hw).le).trans hj)
  ring

theorem exists_tilt (b s : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i < 1) :
    ∃ w, 0 ≤ w ∧ ∀ v, 0 ≤ v → objective b s w ≤ objective b s v := by
  let M (i : I) := (restricted b s (zeroWord I) * b i)⁻¹
  have hm : 0 ≤ M := fun i =>
    inv_nonneg.mpr (mul_nonneg (restricted_zero_pos b s hs1).le (hb i))
  have h0 : (0 : I → ℝ) ∈ Set.Icc 0 M := ⟨le_rfl,hm⟩
  obtain ⟨w,hw,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ (objective_cts b s M)
  refine ⟨w,hw.1,fun v hv => ?_⟩
  by_cases hj : objective b s v ≤ 1
  · exact (hmin (cap b s v hb hs hs1 hv hj)).trans_eq (trim_eq b s v)
  exact (hmin h0).trans ((objective_origin b s hs (fun i => (hs1 i).le)).trans
    (le_of_not_ge hj))

end
end PhasePrices.RankTransport
