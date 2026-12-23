import CutOverlaps.PlaceSelectLensFit
import CutOverlaps.PacketGainAngleLimit

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

open Grid

variable {ε θ D C M : ℝ} {T N B R k : ℕ}

abbrev Precision (D ε θ : ℝ) := Probe.Accuracy ε (θ+1-D)


theorem precision (pos : 0 < ε) (small : ε ≤ 1) (lt : θ < D) :
    Nonempty (Precision D ε θ) :=
  Probe.accuracy pos small (by linarith only [lt])

theorem five_tolerance (x : ℝ) : tolerance (5*x) = (tolerance x)^5 := by
  rw [show 5*x = 4*x+x by ring,tolerance_add,four_tolerance,pow_succ _ 4]

theorem count_estimate (hn : 0 < N) (hr : 0 < R) (time : (T:ℝ) ≤ M*N) :
    (listCost T k B (k*R):ℝ) * (4*R^3) ≤
      (8*(M+1)*(2*k+1)^4)*(N:ℝ)*B*R^5 := by
  have one : (1:ℝ) ≤ N := by exact_mod_cast hn
  have many : (1:ℝ) ≤ R := by exact_mod_cast hr
  have a : (T:ℝ)+1 ≤ (M+1)*N := by linarith only [one,time]
  have b : 2*((k:ℝ)*R)+1 ≤ (2*k+1)*R := by linarith only [many]
  unfold listCost
  push_cast
  calc
    _ ≤ ((M+1)*N*((2*(k:ℝ)+1)^2*B))*(2*((2*k+1)*R)^2)*(4*R^3) := by
      have pos : 0 ≤ (M+1)*N := (by positivity : (0:ℝ) ≤ T+1).trans a
      gcongr
    _ = _ := by ring

theorem list_bound (a : Precision D ε θ) (k : ℕ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ T B R : ℕ, 0 < R → (T:ℝ) ≤ M*n →
      B*tolerance (θ*n) ≤ 1 → R*tolerance (a.κ/2*n) ≤ 1 →
      listCost T k B (k*R) * tolerance ((D-a.α)*n) ≤ Probe.allowance R/R := by
  let A := 8*(M+1)*(2*k+1:ℝ)^4
  have margin : 0 < D-a.α-θ-5*(a.κ/2) := by linarith only [a.margin,a.room]
  filter_upwards [polynomial_payment margin A 1,eventually_gt_atTop 0] with n pay hn
  intro T B R hr time list card
  rw [pow_one] at pay
  have mark : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have step := count_estimate (k := k) (B := B) hn hr time
  have split : (D-a.α)*n = (D-a.α-θ-5*(a.κ/2))*n + θ*n + 5*(a.κ/2*n) := by ring
  rw [Probe.allowance,le_div_iff₀ mark,le_div_iff₀ (by positivity)]
  have power := pow_le_one₀ (mul_nonneg (Nat.cast_nonneg R)
    (tolerance_pos (a.κ/2*n)).le) card (n := 5)
  rw [mul_pow] at power
  have full : (listCost T k B (k*R):ℝ) * (4*R^3) * tolerance ((D-a.α)*n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right step (tolerance_pos _).le).trans ?_
    rw [split,tolerance_add,tolerance_add,five_tolerance]
    calc
      _ = A*n*tolerance ((D-a.α-θ-5*(a.κ/2))*n) * (B*tolerance (θ*n)) *
          (R^5*(tolerance (a.κ/2*n))^5) := by unfold A; ring
      _ ≤ 1*1*1 := mul_le_mul (mul_le_mul pay list (mul_nonneg (Nat.cast_nonneg _)
        (tolerance_pos _).le) zero_le_one) power
        (mul_nonneg (by positivity) (pow_nonneg (tolerance_pos _).le _)) (by norm_num)
      _ = 1 := by norm_num
  linarith only [full]

end Lens

end CutOverlaps.History.Sets
