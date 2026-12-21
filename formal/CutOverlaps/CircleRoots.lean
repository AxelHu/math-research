import CutOverlaps.CircleLevels
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Avoid all radial projections of roots. One choice
covers all coefficients at once, including repeated roots.
The coefficient ratios are estimated by linear factors. -/

noncomputable section
open Finset Polynomial
namespace CutOverlaps.Barrier

variable {z w : ℂ} {K : ℝ} {n : ℕ} {P : ℕ → ℂ[X]}

theorem factors (s : Multiset ℂ) (positive : 0 ≤ K)
    (all : ∀ x ∈ s, dist z x ≤ K * dist w x) :
    ‖(s.map (z - ·)).prod‖ ≤ K^s.card * ‖(s.map (w - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have le := all x (Multiset.mem_cons_self _ _)
    rw [dist_eq_norm,dist_eq_norm] at le
    have step := ih (fun y hy => all y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,
      norm_mul,norm_mul,Multiset.card_cons,pow_succ]
    refine (mul_le_mul le step (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem ratio (p : ℂ[X]) (small : p.natDegree ≤ n) (big : 1 ≤ K)
    (all : ∀ x ∈ p.roots, dist z x ≤ K * dist w x) :
    ‖p.eval z‖ ≤ K^n * ‖p.eval w‖ := by
  have pos := zero_le_one.trans big
  have degree : p.roots.card ≤ n := (card_roots' p).trans small
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots z,(IsAlgClosed.splits p).eval_eq_prod_roots w,
    norm_mul,norm_mul,mul_left_comm (K^n)]
  exact mul_le_mul_of_nonneg_left ((factors _ pos all).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big degree) (norm_nonneg _))) (norm_nonneg _)

def roots (P : ℕ → ℂ[X]) (n : ℕ) : Finset ℂ := by
  classical
  exact (range n).biUnion (fun i => (P i).roots.toFinset)

theorem member {i : ℕ} (hi : i ∈ range n) (hx : z ∈ (P i).roots) :
    z ∈ roots P n := by
  classical
  exact mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr hx⟩

theorem count (small : ∀ i ∈ range n, (P i).natDegree ≤ n) : (roots P n).card ≤ n*n := by
  classical
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range n, n := sum_le_sum fun i hi =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (small i hi))
    _ = _ := by simp

end CutOverlaps.Barrier
