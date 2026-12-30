module
public import RankTransport.Tilt

/-!
# Unrestricted infimum and the finite minimum with hard constraints
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

def dual (b s w : I → ℝ) :=
  expense b w * (∑ x, binary s x * (weight w x)⁻¹)

def dualValues (b s : I → ℝ) := (dual b s) '' {w | 0 ≤ w}

lemma objective_le_dual (b s w : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) (hw : 0 ≤ w) :
    objective b s w ≤ dual b s w := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (expense_pos hb hw).le
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr (weight_pos hw x)).le
  unfold restricted
  split
  · exact le_rfl
  exact binary_nn s hs hs1 x

def impose (b w : I → ℝ) (t : ℝ) (i : I) := w i + if b i = 0 then t else 0

omit [Fintype I] [DecidableEq I] in
lemma impose_le (b w : I → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    w ≤ impose b w t := by
  intro i
  unfold impose
  split
  · exact le_add_of_nonneg_right ht
  simp

omit [DecidableEq I] in
lemma impose_expense (b w : I → ℝ) (t : ℝ) : expense b (impose b w t) = expense b w := by
  unfold expense
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : b i = 0 <;> simp [hi,impose]

omit [DecidableEq I] in
lemma impose_weight (b w : I → ℝ) (t : ℝ) (ht : 0 ≤ t) (x : I → Bool) :
    weight w x ≤ weight (impose b w t) x :=
  add_le_add_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (impose_le b w t ht i) (bit_nn _)) _

omit [DecidableEq I] in
lemma forbidden_weight (b w : I → ℝ) (hw : 0 ≤ w) (t : ℝ) (ht : 0 ≤ t)
    (x : I → Bool) (hx : ¬allowed b x) : 1 + t ≤ weight (impose b w t) x := by
  unfold allowed at hx
  push Not at hx
  obtain ⟨i,hi,hxi⟩ := hx
  have h : x i = true := by cases h : x i <;> simp_all
  have hn := hw.trans (impose_le b w t ht)
  refine add_le_add_right (le_trans ?_ (single_le_sum
    (f := fun j => impose b w t j * bit (x j))
    (fun j _ => mul_nonneg (hn j) (bit_nn _)) (mem_univ i))) _
  simpa [impose,h,hi,bit] using hw i

/-- Finite approximation with an explicit error independent of the number
of hard coordinates. -/
lemma approximate_dual (b s w : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) (hw : 0 ≤ w) (t : ℝ) (ht : 0 ≤ t) :
    dual b s (impose b w t) ≤ objective b s w + expense b w / (1+t) := by
  rw [dual,impose_expense,objective,div_eq_mul_inv,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (expense_pos hb hw).le
  have he : (1 + t)⁻¹ = ∑ x, binary s x * (1 + t)⁻¹ := by
    rw [← sum_mul,binary_total,one_mul]
  rw [he,response,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hQ := binary_nn s hs hs1 x
  unfold restricted
  split
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (inv_anti₀ (weight_pos hw _) (impose_weight b w t ht x)) hQ)
      (mul_nonneg hQ (by positivity))
  rename_i hx
  rw [zero_mul,zero_add]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (forbidden_weight b w hw t ht x hx)) hQ

theorem dual_glb (b s w : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i ≤ 1) (hw : 0 ≤ w)
    (hm : ∀ v, 0 ≤ v → objective b s w ≤ objective b s v) :
    IsGLB (dualValues b s) (objective b s w) := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact (hm v hv).trans (objective_le_dual b s v hb hs hs1 hv)
  intro z hz
  by_contra! h
  have hE := expense_pos hb hw
  let t := expense b w / (z - objective b s w)
  have ht : 0 < t := div_pos hE (sub_pos.mpr h)
  have hL := hz (show dual b s (impose b w t) ∈ dualValues b s from
    ⟨_,hw.trans (impose_le b w t ht.le),rfl⟩)
  have he := hL.trans (approximate_dual b s w hb hs hs1 hw t ht.le)
  have heq : t * (z - objective b s w) = expense b w := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  have hf := (le_div_iff₀ (show 0 < 1 + t by positivity)).mp (sub_le_iff_le_add'.mpr he)
  linarith

end
end PhasePrices.RankTransport
