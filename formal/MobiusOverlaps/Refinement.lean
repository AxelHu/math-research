import MobiusOverlaps.Polynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Cost of refining a map into a finite fibre. The logarithms in
this file are natural. No equal-probability hypothesis is used. -/

noncomputable section
open Real
namespace MobiusOverlaps.Small

variable {X : Type*} {F : Finset X} {p : X → ℝ} {N : ℕ}

def info (x : ℝ) := -(x*log x)

theorem info_refine (ne : F.Nonempty) (hp : ∀ x ∈ F, 0 < p x) (size : F.card ≤ N) :
    info (∑ x ∈ F, p x) ≤ ∑ x ∈ F, info (p x) ∧
    ∑ x ∈ F, info (p x) ≤ info (∑ x ∈ F, p x) + (∑ x ∈ F, p x)*log N := by
  let s := ∑ x ∈ F, p x
  have hs : 0 < s := Finset.sum_pos hp ne
  have hn : 0 < (N:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ne).trans_le size
  have hx (x) (h : x ∈ F) : p x ≤ s :=
    Finset.single_le_sum (f := p) (fun z hz => (hp z hz).le) h
  constructor
  · unfold info
    rw [Finset.sum_mul,Finset.sum_neg_distrib,neg_le_neg_iff]
    exact Finset.sum_le_sum (fun x h =>
      mul_le_mul_of_nonneg_left (log_le_log (hp x h) (hx x h)) (hp x h).le)
  have term (x) (h : x ∈ F) :
      info (p x) ≤ -(p x * log s) + p x*log N + (s/N-p x) := by
    have a := hp x h
    have b := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show 0 < s/(N*p x) by positivity)) a.le
    rw [log_div hs.ne' (by positivity),log_mul hn.ne' a.ne',show (s/(N*p x) - 1)*p x = s/N-p x by field_simp] at b
    unfold info
    linarith
  have rest : ∑ x ∈ F, (s/N - p x) ≤ 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_nonpos]
    calc
      _ ≤ (N:ℝ) * (s/N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
      _ = _ := mul_div_cancel₀ s hn.ne'
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ←Finset.sum_mul,←Finset.sum_mul]
  exact add_le_of_nonpos_right rest
