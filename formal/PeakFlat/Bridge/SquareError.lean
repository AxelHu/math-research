import PeakFlat.Bridge.Geometric
import Mathlib.Algebra.Order.Round

/-! Finite linear combinations of translates preserve square summability.
If f satisfies a recurrence then the residual after rounding depends only
on the rounding errors. -/

noncomputable section
namespace PeakBridge
open Filter Topology Finset

def SquareSum (f : ℕ → ℝ) : Prop := Summable (fun n => |f n| ^ 2)

theorem SquareSum.shift {f : ℕ → ℝ} (h : SquareSum f) (k : ℕ) : SquareSum (translateSeq f k) :=
  (summable_nat_add_iff k).mpr h

theorem SquareSum.add {f g : ℕ → ℝ} (hf : SquareSum f) (hg : SquareSum g) :
    SquareSum (fun n => f n+g n) := by
  unfold SquareSum at *
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    ((hf.add hg).mul_left 2)
  simp only [sq_abs]
  nlinarith [sq_nonneg (f n-g n)]

theorem SquareSum.mul {f : ℕ → ℝ} (hf : SquareSum f) (c : ℝ) :
    SquareSum (fun n => f n*c) := by
  unfold SquareSum at *
  simp only [abs_mul,mul_pow]
  exact hf.mul_right _

theorem SquareSum.finite_combination {f : ℕ → ℝ} (hf : SquareSum f) {d : ℕ} (c : Fin d → ℝ) :
    SquareSum (PeakBridge.combine f c) := by
  have h (s : Finset (Fin d)) : SquareSum (fun n => ∑ i ∈ s, f (n+i.val)*c i) := by
    induction s using Finset.induction_on with
    | empty => simp [SquareSum]
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact ((hf.shift i.val).mul (c i)).add ih
  exact h univ

theorem SquareSum.residual {f a : ℕ → ℝ} {d : ℕ} {c : Fin d → ℝ}
    (h : (LinearRecurrence.mk d c).IsSolution f) (he : SquareSum (fun n => f n-a n)) :
    SquareSum (defect a c) := by
  let e := fun n => f n-a n
  have hv : defect a c = fun n => combine e c n + (translateSeq e d n)*(-1) := by
    funext n
    have h' : f (n+d) = combine f c n :=
      (h n).trans (sum_congr rfl (fun _ _ => mul_comm _ _))
    unfold defect translateSeq e
    rw [h']
    simp only [combine,sub_mul,sum_sub_distrib]
    ring
  rw [hv]
  exact (he.finite_combination c).add ((he.shift d).mul (-1))

theorem SquareSum.small_windows {f : ℕ → ℝ} (h : SquareSum f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ n : ℕ, (∑ i : Fin n, |f (i.val+k)| ^ 2) ≤ δ^2 := by
  have ht := tendsto_sum_nat_add (fun n => |f n|^2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds
    (show (0:ℝ)<δ^2 by positivity)))
  refine ⟨N,fun k hk n => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => |f (i+k)|^2)]
  have hs : Summable (fun i => |f (i+k)|^2) := h.shift k
  exact (hs.sum_le_tsum (range n) (fun _ _ => sq_nonneg _)).trans (le_of_lt (hN k hk))

theorem round_growth {f : ℕ → ℝ} (hf : FiniteShifts f) :
    ∃ q C : ℝ, 1 ≤ q ∧ 0 ≤ C ∧ ∀ n, |(round (f n):ℝ)| ≤ C*q^n := by
  obtain ⟨q,C,hq,hC,h⟩ := hf.growth
  refine ⟨q,C+1,hq,by positivity,fun n => ?_⟩
  have ha := abs_sub_round (f n)
  have hb := abs_sub (f n) (f n - (round (f n) : ℝ))
  rw [sub_sub_cancel] at hb
  linarith only [hb,ha,h n,one_le_pow₀ hq (n:=n)]

end PeakBridge
