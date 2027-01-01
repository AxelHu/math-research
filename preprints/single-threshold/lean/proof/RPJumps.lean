import RPWeight
import RPProfile
import LatticeRead.Recursion

/-! # Uniform control of all fixed lattice jumps -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}

variable {h : ℝ} {F : ℝ → ℝ} {A : ℝ}

lemma forward (w : Walk p m) (hh : 0 < h) (c : Controlled p m h F)
    (e : Envelope F A) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ R → ∀ n : ℤ, 0 ≤ n →
       (n:ℝ) * |diff (sample h F x) n| ≤ K := by
  obtain ⟨K,hk,hK⟩ := inverse_time w (2*A+h)
    (∑ u ∈ taps m, p u.1 * (2*(A + R + |(u.2.2:ℝ)| *h)))
  exact ⟨K,hk,fun x hx ↦ hK _ (lattice w c.below x) (c.bounded x)
    (e.delta hh x) (e.window hh w hx)⟩

lemma path_abs (a : ℤ → ℝ) (n k : ℤ) :
    |a (n+k)-a n| ≤ ∑ j ∈ stretch k, |diff a (n+j)| := by
  rcases le_total 0 k with hk | hk
  · rw [stretch,min_eq_left hk,max_eq_right hk]
    have hs := Finset.abs_sum_le_sum_abs (s := Finset.Ico 0 k) (f := fun j ↦ diff a (n+j))
    rw [telescope a hk,add_zero] at hs
    exact hs
  · rw [stretch,min_eq_right hk,max_eq_left hk,abs_sub_comm]
    have hs := Finset.abs_sum_le_sum_abs (s := Finset.Ico k 0) (f := fun j ↦ diff a (n+j))
    rw [telescope a hk,add_zero] at hs
    exact hs

lemma sample_swap (h : ℝ) (F : ℝ → ℝ) (x : ℝ) (n j : ℤ) :
    diff (sample h F x) (n+j) = diff (sample h F (x+j*h)) n := by
  simp only [diff,sample,Int.cast_add,Int.cast_one]
  ring_nf

theorem each_jump (w : Walk p m) (hh : 0 < h) (c : Controlled p m h F)
    (e : Envelope F A) (R : ℝ) (k : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ R → ∀ n : ℤ, 0 ≤ n →
       (n:ℝ) * |excess F (x+n*h) (k*h)| ≤ K := by
  choose K hk hK using fun j : ℤ ↦ forward w hh c e (R+|j*h|)
  refine ⟨∑ j ∈ stretch k, K j,Finset.sum_nonneg fun j _ ↦ hk j,?_⟩
  intro x hx n hn
  have hv : excess F (x+n*h) (k*h) = sample h F x (n+k)-sample h F x n := by
    rw [excess,sample,sample,Int.cast_add,add_mul,← add_assoc]
    ring
  rw [hv]
  refine (mul_le_mul_of_nonneg_left (path_abs _ _ _) (by exact_mod_cast hn : (0:ℝ) ≤ n)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [sample_swap]
    exact hK j _ ((abs_add_le _ _).trans (add_le_add hx le_rfl)) n hn

end LatticeRead.RightPhase
end
