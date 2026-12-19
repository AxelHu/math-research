import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function
open scoped ENNReal BigOperators
namespace ConditionalPowers.OriginalFrostmanFlow
variable {A:Type*} [Fintype A]
def flow (v:List A→ℝ):List A→ℝ
  | [] => v []
  | a::w => flow v w * v (a::w) / (∑ b:A,v (b::w))
theorem bounds (v:List A→ℝ) (nonneg:∀ w,0≤v w) (cut:∀ w,v w≤∑ a:A,v (a::w)) (w:List A):0≤flow v w ∧ flow v w≤v w:=by
  induction w with
  | nil => exact ⟨nonneg _,le_rfl⟩
  | cons a w ih =>
    have sn:0≤∑ b:A,v (b::w):=Finset.sum_nonneg fun _ _=>nonneg _
    have h:flow v w≤∑ b:A,v (b::w):=ih.2.trans (cut _)
    constructor
    · exact div_nonneg (mul_nonneg ih.1 (nonneg _)) sn
    · by_cases z:(∑ b:A,v (b::w))=0
      · simpa [flow,z] using nonneg (a::w)
      · apply (div_le_iff₀ (lt_of_le_of_ne sn (Ne.symm z))).mpr
        rw [mul_comm (v (a::w))]
        exact mul_le_mul_of_nonneg_right h (nonneg _)
theorem conserve (v:List A→ℝ) (nonneg:∀ w,0≤v w) (cut:∀ w,v w≤∑ a:A,v (a::w)) (w:List A):
    (∑ a:A,flow v (a::w))=flow v w:=by
  have h:=bounds v nonneg cut w
  by_cases z:(∑ a:A,v (a::w))=0
  · have zero:flow v w=0:=le_antisymm (by linarith [cut w]) h.1
    simp [flow,z,zero]
  · simp only [flow,←Finset.sum_div,←Finset.mul_sum];exact mul_div_cancel_right₀ _ z
variable {X:Type*} [MeasurableSpace X]
/-- Finite depth is an actual finite atomic measure, not just a formal maximum flow. -/
def atoms (v:List A→ℝ) (pick:List A→X) (w:List A):ℕ→Measure X
  | 0 => ENNReal.ofReal (flow v w) • Measure.dirac (pick w)
  | n+1 => ∑ a:A,atoms v pick (a::w) n
theorem total (v:List A→ℝ) (nonneg:∀ w,0≤v w) (cut:∀ w,v w≤∑ a:A,v (a::w))
    (pick:List A→X) (w:List A) (n:ℕ):(atoms v pick w n) univ=ENNReal.ofReal (flow v w):=by
  induction n generalizing w with
  | zero=>simp [atoms]
  | succ n ih=>
    simp only [atoms,Measure.finset_sum_apply,ih]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun a _=>(bounds v nonneg cut (a::w)).1),conserve v nonneg cut w]
/-- In particular an open set which misses the original geometric cell has zero mass at every refinement, even if empty children had arbitrary representatives. -/
theorem away (v:List A→ℝ) (nonneg:∀ w,0≤v w) (cut:∀ w,v w≤∑ a:A,v (a::w))
    (S:List A→Set X) (nested:∀ a w,S (a::w)⊆S w) (pick:List A→X) (ok:∀ w,v w≠0 → pick w∈S w)
    (w:List A) (n:ℕ) {B:Set X} (mB:MeasurableSet B) (disj:Disjoint B (S w)):(atoms v pick w n) B=0:=by
  induction n generalizing w with
  | zero=>
    by_cases z:v w=0
    · have h:=bounds v nonneg cut w;have zz:flow v w=0:=by linarith
      simp [atoms,zz]
    · have miss:pick w∉B:=fun hb=>Set.disjoint_left.mp disj hb (ok _ z)
      simp [atoms,Measure.dirac_apply' _ mB,miss]
  | succ n ih=>
    simp only [atoms,Measure.finset_sum_apply];exact Finset.sum_eq_zero fun a _=>ih _ (disj.mono_right (nested a w))
#print axioms bounds
#print axioms conserve
#print axioms away
end ConditionalPowers.OriginalFrostmanFlow
