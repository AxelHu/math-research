import CutOverlaps.HistoryBridgeError
import CutOverlaps.HistoryJetDecoder

/-! A single scale works for all values, inverse errors and input
widths of the finitely many marker charts. -/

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

structure Chart (C : MarkerChart seg) (L : ℝ) : Prop where
  big : 1 ≤ L
  val : ∀ x ∈ seg, |C.C x| ≤ L
  left : ∀ x ∈ seg, ∀ y, L * |y - C.C x| ≤ 1 → |C.L y - x| ≤ L * |y - C.C x|

theorem Chart.mono (h : Chart C L) (le : L ≤ M) : Chart C M := by
  refine ⟨h.big.trans le,fun x hx => (h.val x hx).trans le,?_⟩
  intro x hx y bound
  have e := mul_le_mul_of_nonneg_right le (abs_nonneg (y - C.C x))
  exact (h.left _ hx _ (e.trans bound)).trans e

theorem Chart.lower (h : Chart C L) (hx : x ∈ seg) (hy : y ∈ seg) :
    |y-x| ≤ L * |C.C y - C.C x| := by
  rcases le_total (L * |C.C y - C.C x|) 1 with le|large
  · simpa only [C.left hy] using h.left x hx _ le
  exact le_trans (abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩) large

theorem chart (C : MarkerChart seg) : ∃ L : ℝ, Chart C L := by
  have cont : ContinuousOn C.C seg := (show AnalyticOnNhd ℝ C.C seg from C.analytic).continuousOn
  have compact := isCompact_Icc.image_of_continuousOn cont
  have inside : C.C '' seg ⊆ {y | AnalyticAt ℝ C.L y} := by
    rintro _ ⟨x,hx,rfl⟩
    exact C.invAnalytic _ hx
  obtain ⟨r,pr,near⟩ := compact.exists_cthickening_subset_open (isOpen_analyticAt ℝ _) inside
  have an : AnalyticOnNhd ℝ C.L (cthickening r (C.C '' seg)) := fun _ h => near h
  obtain ⟨M,b⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  obtain ⟨V,h⟩ := compact.cthickening.exists_bound_of_continuousOn
    (show ContinuousOn (deriv C.L) (cthickening r (C.C '' seg)) from
      fun x hx => (an x hx).deriv.continuousAt.continuousWithinAt)
  let L := max (max 1 M) (max V (1/r))
  have big : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have val : M ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have slope : V ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have small : 1 ≤ L*r := (div_le_iff₀ pr).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L,big,fun x hx => (Real.norm_eq_abs _).symm.trans_le ((b x hx).trans val),?_⟩
  intro x hx y close
  have hy : y ∈ closedBall (C.C x) r :=
    mem_closedBall.mpr ((Real.dist_eq _ _).trans_le
      (le_of_mul_le_mul_left (close.trans small) (zero_lt_one.trans_le big)))
  have sub : closedBall (C.C x) r ⊆ cthickening r (C.C '' seg) :=
    fun _ hw => mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx) (mem_closedBall.mp hw)
  have e := (convex_closedBall (C.C x) r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (an t (sub ht)).differentiableAt) (fun t ht => (h _ (sub ht)).trans slope)
    (mem_closedBall_self pr.le) hy
  rwa [C.left hx,Real.norm_eq_abs,Real.norm_eq_abs] at e

end CutOverlaps.History.Scaled
