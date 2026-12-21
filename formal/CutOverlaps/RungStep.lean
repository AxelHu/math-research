import CutOverlaps.RungMask

/-! A single path of reference representatives.
The backwards geometric recursion is a deterministic
weighted square estimate. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer

variable {E : Type*} [PseudoMetricSpace E] (a : ℕ → E)

def jump (k : ℕ) := ((2:ℝ)^k * dist (a k) (a (k+1)))^2

def energy (t T : ℕ) := ∑ k ∈ Ico t T, ratio t k * jump a k

def error (t T : ℕ) := ((2:ℝ)^t * dist (a t) (a T))^2

theorem step (t T : ℕ) :
    error a t T ≤ 2*jump a t + error a (t+1) T / 2 := by
  have h := mul_le_mul_of_nonneg_left (dist_triangle (a t) (a (t+1)) (a T))
    (by positivity : 0 ≤ (2:ℝ)^t)
  unfold error jump
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) dist_nonneg) h 2).trans ?_
  rw [pow_succ _ t]
  nlinarith only [sq_nonneg ((2:ℝ)^t*dist (a t) (a (t+1)) -
    2^t*dist (a (t+1)) (a T))]

theorem first {t T : ℕ} (h : t < T) :
    energy a t T = jump a t + energy a (t+1) T / 2 := by
  have eq : Ico t T = insert t (Ico (t+1) T) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  rw [energy,energy,eq,sum_insert (by simp),diagonal,one_mul,sum_div]
  refine congrArg (jump a t + ·) (sum_congr rfl fun k _ => ?_)
  rw [next]
  ring

theorem path_length (T n t : ℕ) (e : t+n=T) : error a t T ≤ 2*energy a t T := by
  induction n generalizing t with
  | zero =>
    have eq : t=T := by omega
    simp [eq,error,energy]
  | succ n ih =>
    have good := ih (t+1) (by omega)
    rw [first a (by omega : t < T)]
    linarith only [step a t T,good]

theorem path {t T : ℕ} (h : t ≤ T) : error a t T ≤ 2*energy a t T :=
  path_length a T (T-t) t (by omega)

end CutOverlaps.Dictionary.Transfer
