import CutOverlaps.HistoryBridgePrepared
import CutOverlaps.HistoryJetHalo

/-! The inverse of the fixed linearizing coordinate stays in the
same invariant extension for the whole family of outer words. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open DistinctPressure Metric
variable {C : MarkerChart seg} {X Y : ℝ → ℝ}
open MobiusOverlaps.Cuts Components Distortion
variable {A : Type*} {f : A → ℝ → ℝ}

theorem anchor (c : MarkerChart seg) (hz : z ∈ seg) (at0 : c.C z = 0) (pa : 0 < a) :
    ∃ R B : ℝ, 0 < R ∧ 1 ≤ B ∧ AnalyticOnNhd ℝ c.L (disk R) ∧
      MapsTo c.L (disk R) (halo a) ∧ ∀ x ∈ disk R, 1 ≤ B * |deriv c.L x| := by
  have an := c.invAnalytic _ hz
  have left := c.left hz
  have reg := c.deriv_mul hz
  rw [at0] at an left reg
  have pos : 0 < |deriv c.L 0| :=
    abs_pos.mpr (left_ne_zero_of_mul_eq_one reg)
  let B := max 1 (2 / |deriv c.L 0|)
  have big : 1 ≤ B := le_max_left _ _
  have lo : 1 < B * |deriv c.L 0| :=
    (by norm_num : (1:ℝ) < 2).trans_le ((div_le_iff₀ pos).mp (le_max_right _ _))
  have interior : c.L 0 ∈ Ioo (-a) (1+a) := by
    rw [left]; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have around := an.eventually_analyticAt.and
    ((an.continuousAt.eventually (isOpen_Ioo.mem_nhds interior)).and
      ((continuousAt_const.mul an.deriv.continuousAt.abs).eventually (lt_mem_nhds lo)))
  obtain ⟨R,p,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp around
  have all (x : ℝ) (hx : x ∈ disk R) : x ∈ closedBall (0:ℝ) R := by
    rwa [mem_closedBall,Real.dist_eq,sub_zero,←radius]
  exact ⟨R,B,p,big,fun _ hx => (h (all _ hx)).1,
    fun _ hx => Ioo_subset_Icc_self (h (all _ hx)).2.1,fun _ hx => (h (all _ hx)).2.2.le⟩

end CutOverlaps.History.Scaled
