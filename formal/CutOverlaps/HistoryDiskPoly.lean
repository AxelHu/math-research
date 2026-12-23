import CutOverlaps.HistoryDiskTransition

/-! The polynomial used to move between equal tags is the
normalized Taylor polynomial minus the identity. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

variable {C δ H : ℝ} {d D : ℕ} {γ : ℂ} {u v : ℂ → ℂ} {I : Set ℂ}

def scaled (f : ℂ → ℂ) (γ : ℂ) (j : ℕ) :=
  coeff 0 f j * γ^j / γ - if j = 1 then 1 else 0

def correction (D : ℕ) (f : ℂ → ℂ) (γ : ℂ) (j : Fin (D+1)) := scaled f γ j

theorem rescale (hd : 0 < D) (f : ℂ → ℂ) (γ z : ℂ) :
    z + ∑ j, correction D f γ j * z^j.val =
      (∑ j ∈ Finset.range (D+1), coeff 0 f j * (γ*z)^j) / γ := by
  have identity : (∑ j ∈ Finset.range (D+1), (if j = 1 then (1:ℂ) else 0)*z^j) = z := by
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_range,show 1 < D+1 by omega,
      if_true,pow_one]
  rw [show (∑ j, correction D f γ j * z^j.val) =
    ∑ j ∈ Finset.range (D+1), scaled f γ j * z^j from
    Fin.sum_univ_eq_sum_range (fun j => scaled f γ j * z^j) (D+1)]
  simp only [scaled,sub_mul,Finset.sum_sub_distrib]
  rw [identity,add_sub_cancel,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

def polyLoss (D : ℕ) (r C : ℝ) := (2/r*C)^(D+1)*C

theorem Bound.residual (h : Bound f 0 r C) (hd : 0 < D) (pg : 0 < ‖γ‖)
    (small : ‖γ‖*C < r) (hz : ‖z‖ ≤ C) :
    ‖(z + ∑ j, correction D f γ j * z^j.val) - f (γ*z)/γ‖ ≤
      polyLoss D r C * ‖γ‖^D := by
  have box : ‖γ*z‖ ≤ ‖γ‖*C := by rw [norm_mul];gcongr
  have sub : γ*z ∈ ball (0:ℂ) r := by rw [mem_ball,dist_zero_right];exact box.trans_lt small
  have rem := h.remainder (D+1) sub
  simp only [sub_zero,dist_zero_right] at rem
  rw [rescale hd,←sub_div,norm_div,div_le_iff₀ pg,norm_sub_rev]
  refine rem.trans ?_
  have nn := h.nn
  have pr := h.positive
  calc
    _ ≤ (2/r*(‖γ‖*C))^(D+1)*C := by gcongr
    _ = _ := by unfold polyLoss; rw [←mul_assoc,mul_right_comm (2/r) ‖γ‖,mul_pow,pow_succ ‖γ‖];ring

end CutOverlaps.History.Disks
