import TangentBands.Restriction
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! A permitted final target restricts the next grid label to a
bounded box after subtracting the actual past in the true map.
The net point is used only for the label, not for the past. -/
noncomputable section
namespace ConditionalPowers.LabelNetGeometry
open Metric Finset
variable {J : Type*} [Fintype J] [DecidableEq J]

def gridLabel (x : J→ℝ) : J→ℤ := fun j=>⌊x j⌋

def labelWindow (x : J→ℝ) (C : ℕ) : Finset (J→ℤ) :=
  Fintype.piFinset fun j=>Icc (⌊x j⌋-(C:ℤ)) (⌊x j⌋+(C:ℤ))

theorem bounded_floor {x y : ℝ} {C : ℕ} (h : |x-y|≤C) :
    ⌊y⌋-(C:ℤ)≤⌊x⌋ ∧ ⌊x⌋≤⌊y⌋+(C:ℤ) := by
  have h' := abs_le.mp h
  have h₁ := Int.floor_le_floor (show y≤x+C by linarith only [h'.1])
  have h₂ := Int.floor_le_floor (show x≤y+C by linarith only [h'.2])
  rw [Int.floor_add_natCast] at h₁ h₂
  exact ⟨by omega,h₂⟩

theorem window_contains (x y : J→ℝ) (n : ℕ) (h : ‖x-y‖≤n) :
    gridLabel x∈labelWindow y n := by
  apply Fintype.mem_piFinset.mpr
  intro j
  exact Finset.mem_Icc.mpr (bounded_floor (show |x j-y j|≤n from (norm_le_pi_norm (x-y) j).trans h))

theorem label_window_card (x : J→ℝ) (C : ℕ) :
    (labelWindow x C).card=(2*C+1)^Fintype.card J := by
  unfold labelWindow
  rw [Fintype.card_piFinset]
  have h (j : J) : (Icc (⌊x j⌋-(C:ℤ)) (⌊x j⌋+(C:ℤ))).card=2*C+1 := by
    rw [Int.card_Icc]
    omega
  simp_rw [h,Finset.prod_const,Finset.card_univ]

theorem past_relative_label
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : E→L[ℝ] (J→ℝ)) (past child remainder : E) (target : J→ℝ)
    {r C : ℝ} (hr : 0<r)
    (hn : ‖P-Q‖≤r) (hChild : ‖child‖≤C) (hRemain : ‖P remainder‖≤C)
    (hTarget : ‖P (past+child+r • remainder)-target‖≤r*C)
    (n : ℕ) (hC : 3*C≤n) :
    gridLabel (r⁻¹ • Q child)∈labelWindow (r⁻¹ • (target-P past)) n := by
  have hRel : ‖P child+r • P remainder-(target-P past)‖≤r*C := by
    simpa only [map_add,map_smul,sub_sub_eq_add_sub,add_comm,add_left_comm,add_assoc] using hTarget
  have H := TangentBands.net_hit hr hn hChild hRemain hRel
  have hH : ‖Q child-(target-P past)‖≤r*(3*C) := H.trans_eq (by ring)
  apply window_contains
  rw [← smul_sub,norm_smul_of_nonneg (inv_nonneg.mpr hr.le)]
  refine (mul_le_mul_of_nonneg_left hH (inv_nonneg.mpr hr.le)).trans ?_
  rw [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  exact hC

end ConditionalPowers.LabelNetGeometry
