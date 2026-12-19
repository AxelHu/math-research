import PeakCoeff.Window.Average
import PeakCoeff.Window.ThresholdSeries

/-! Periodic lower bounds for the unrestricted real optimization.
Averaging over starting points removes any divisibility condition on
the time horizon. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Filter Topology Finset

structure Cycle (s N : ℕ) (y : ℕ → ℝ) : Prop where
  close : y N = y 0
  step : ∀ n : ℕ,n<N → (s:ℝ)*y (n+1)+π=y n ∨ (s:ℝ)*y (n+1)+π=y n+2*π

def total (δ : ℝ) (N : ℕ) (y : ℕ → ℝ) := ∑ n ∈ range N, observable δ (y (n+1))

namespace Cycle
variable {s N : ℕ} {y : ℕ → ℝ} (h : Cycle s N y)
include h

theorem shift (f : ℝ → ℝ) :
    ∑ n ∈ range N, f (y n) = ∑ n ∈ range N, f (y (n+1)) := by
  have he := (sum_range_succ (fun n => f (y n)) N).symm.trans
    (sum_range_succ' (fun n => f (y n)) N)
  rw [h.close] at he
  exact add_right_cancel he

variable (hs : 3≤s)
include hs

theorem horizon (δ : ℝ) (M : ℕ) :
    ∑ n ∈ range N, zSum s δ M (y (n+1)) = 2*M*total δ N y := by
  induction M with
  | zero => simp [zSum,angularSum]
  | succ m ih =>
    have he (n : ℕ) (hn : n ∈ range N) :
        zSum s δ (m+1) (y (n+1))=2*observable δ (y (n+1))+zSum s δ m (y n) := by
      rw [zSum_step hs]
      rcases h.step n (mem_range.mp hn) with hr|hr
      · rw [hr]
      · rw [hr,zSum_periodic _ _ _]
    rw [sum_congr rfl he,sum_add_distrib,←mul_sum,h.shift (zSum s δ m),ih]
    unfold total
    push_cast
    ring

theorem average_bound (δ : ℝ) (hN : 0<N) :
    2*total δ N y/N ≤ average s (-angle s+δ) := by
  apply ge_of_tendsto (average_limit _ _)
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hn : 0<(N:ℝ) := by positivity
  have hm : 0<(M:ℝ) := by positivity
  have he : 2*M*total δ N y ≤ (N:ℝ)*best s (-angle s+δ) M := by
    rw [←h.horizon hs]
    calc
      _ ≤ ∑ _ ∈ range N, best s (-angle s+δ) M :=
        sum_le_sum (fun _ _ => zSum_le _ _ _ _)
      _ = _ := by simp
  rw [div_le_div_iff₀ hn hm]
  linarith only [he]

end Cycle

def strand (s : ℕ) (u : ℝ) (n : ℕ) := reference (contact s) n - u/(s:ℝ)^n

variable {s : ℕ} (hs : 3≤s)
include hs

theorem strand_step (u : ℝ) (n : ℕ) :
    (s:ℝ)*strand s u (n+1)+π=strand s u n ∨
    (s:ℝ)*strand s u (n+1)+π=strand s u n+2*π := by
  rw [strand,strand,reference_succ,pow_succ,←div_div,mul_sub,mul_div_cancel₀ _ (positive hs).ne']
  unfold reference
  rcases Nat.even_or_odd n with hn|hn
  · left
    rw [hn.neg_one_pow]
    linarith only [contact_eq s]
  · right
    rw [hn.neg_one_pow]
    linarith only [contact_eq s]

theorem contact_cycle : Cycle s 2 (strand s 0) :=
  ⟨by norm_num [strand,reference],fun n _ => strand_step hs _ n⟩

theorem mean_lower (δ : ℝ) : 2*mean s δ ≤ average s (-angle s+δ) := by
  have he := (contact_cycle hs).average_bound hs δ (by decide)
  norm_num [total,Finset.sum_range_succ,strand,reference,observable] at he
  rw [cos_add,cos_add,cos_neg,sin_neg] at he
  unfold mean
  linarith

end PeakWindow
