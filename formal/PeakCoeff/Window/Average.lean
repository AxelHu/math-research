import PeakCoeff.Digits.OptimalLimit
import PeakCoeff.Window.LocalExtension
import Mathlib.Analysis.Subadditive

/-! The ordinary limit of the maximal angular sums exists for every
phase. Work in the principal coordinate before taking the supremum. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Filter Topology Finset

theorem angular_bounds (s : ℕ) (ω : ℝ) (N : ℕ) (x : ℝ) :
    -(2*(N:ℝ)) ≤ angularSum s ω N x ∧ angularSum s ω N x ≤ 2*N := by
  unfold angularSum
  constructor
  · calc
      _ = ∑ _ ∈ range N, (-2:ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun n _ => by linarith only [neg_one_le_cos ((s:ℝ)^n*x+ω)])
  · calc
      _ ≤ ∑ _ ∈ range N, (2:ℝ) := sum_le_sum
        (fun n _ => mul_le_of_le_one_right (by norm_num) (cos_le_one _))
      _ = _ := by simp [mul_comm]

theorem angular_le (s : ℕ) (ω : ℝ) (N : ℕ) (x : ℝ) : angularSum s ω N x ≤ best s ω N :=
  le_csSup ⟨_, Set.forall_mem_range.2 (fun y => (angular_bounds s ω N y).2)⟩
    (Set.mem_range_self x)

theorem subadditive (s : ℕ) (ω : ℝ) : Subadditive (best s ω) := by
  intro n m
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  rw [angularSum,sum_range_add]
  refine add_le_add (angular_le s ω n x) ?_
  refine le_trans (le_of_eq ?_) (angular_le s ω m ((s:ℝ)^n*x))
  unfold angularSum
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm,pow_add,mul_assoc]

def average (s : ℕ) (ω : ℝ) := (subadditive s ω).lim

theorem average_limit (s : ℕ) (ω : ℝ) :
    Tendsto (fun N : ℕ => best s ω N/N) atTop (𝓝 (average s ω)) := by
  apply (subadditive s ω).tendsto_lim
  refine ⟨-2,Set.forall_mem_range.2 (fun n => ?_)⟩
  by_cases hn : n=0
  · simp [hn]
  rw [le_div_iff₀ (by positivity : 0<(n:ℝ)),neg_mul]
  exact (angular_bounds s ω n 0).1.trans (angular_le s ω n 0)

def zSum (s : ℕ) (δ : ℝ) (N : ℕ) (z : ℝ) :=
  angularSum s (-angle s+δ) N (z+angle s)

theorem zSum_le (s : ℕ) (δ : ℝ) (N : ℕ) (z : ℝ) :
    zSum s δ N z ≤ best s (-angle s+δ) N := angular_le _ _ _ _

theorem zSum_step {s : ℕ} (hs : 3≤s) (δ : ℝ) (N : ℕ) (z : ℝ) :
    zSum s δ (N+1) z = 2*observable δ z + zSum s δ N (s*z+π) := by
  have he : angle s*((s:ℝ)-1)=π :=
    div_mul_cancel₀ _ (by linarith [large hs] : (s:ℝ)-1≠0)
  unfold zSum angularSum
  rw [sum_range_succ',pow_zero,one_mul,show z+angle s+(-angle s+δ)=z+δ by ring,
    add_comm]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [pow_succ,mul_assoc,show (s:ℝ)*(z+angle s) = (s:ℝ)*z+π+angle s
    by linarith only [he]]

theorem zSum_periodic (s : ℕ) (δ : ℝ) (N : ℕ) :
    Function.Periodic (zSum s δ N) (2*π) := by
  intro z
  unfold zSum angularSum
  apply sum_congr rfl
  intro n _
  rw [show (s:ℝ)^n*(z+2*π+angle s)+(-angle s+δ) =
    (s:ℝ)^n*(z+angle s)+(-angle s+δ) + ((s^n:ℕ):ℝ)*(2*π) by push_cast; ring,
    cos_add_nat_mul_two_pi]

end PeakWindow
