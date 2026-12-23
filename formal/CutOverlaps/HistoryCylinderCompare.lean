import CutOverlaps.HistoryBridgeSlope
import CutOverlaps.HistoryJetPropagation
import CutOverlaps.HistoryJetDyadic

/-! Propagation uses the larger of the two observed cylinder
secants. The uniform bound on the interval then yields the finer
estimate relative to either one of them. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open Scaled
open Phase (period period_pos)
variable {U V A S : ℝ → ℝ}

def top (U V : ℝ → ℝ) := max |gap U| |gap V|

theorem relative (nn : 0 ≤ η) (small : η ≤ 1)
    (h : ∀ x ∈ seg, |U x - V x| ≤ η / 4 * top U V) :
    ∀ x ∈ seg, |U x - V x| ≤ η * |gap V| := by
  have t : 0 ≤ top U V := (abs_nonneg _).trans (le_max_left _ _)
  have left := h 0 zero
  have right := h 1 one
  have span : |gap U| ≤ η/4 * top U V + (|gap V| + η/4 * top U V) := by
    rw [abs_sub_comm] at left
    exact (abs_sub_le (U 1) (V 1) (U 0)).trans (add_le_add right
      ((abs_sub_le _ (V 0) _).trans (add_le_add le_rfl left)))
  have le : top U V ≤ 4 * |gap V| := by
    have aux : top U V ≤ η/4 * top U V + (|gap V| + η/4 * top U V) :=
      max_le span (by linarith only [mul_nonneg nn t])
    linarith only [aux,t,mul_le_of_le_one_left t small]
  intro x hx
  exact (h x hx).trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring))

theorem width (cont : ContinuousOn A seg) (low : h ≤ |gap A|) :
    ∃ a b, a + h ≤ b ∧ Icc a b ⊆ A '' seg := by
  have sub := isPreconnected_Icc.image A cont
  have x : A 0 ∈ A '' seg := mem_image_of_mem _ zero
  have y : A 1 ∈ A '' seg := mem_image_of_mem _ one
  rcases le_total (A 0) (A 1) with le|le
  · rw [gap,abs_of_nonneg (sub_nonneg.mpr le)] at low
    exact ⟨A 0,A 1,by linarith,sub.Icc_subset x y⟩
  rw [gap,abs_of_nonpos (sub_nonpos.mpr le)] at low
  exact ⟨A 1,A 0,by linarith,sub.Icc_subset y x⟩

theorem bound (p : 0 < |gap A|) (loc : MapsTo A seg seg)
    (an : AnalyticOnNhd ℝ F seg)
    (est : ∀ x ∈ seg, ∀ y ∈ seg, Bound F x n (M * |deriv F y|)) :
    ∀ x ∈ seg, Bound F x n (M * |gap (F ∘ A)| / |gap A|) := by
  obtain ⟨t,ht,e⟩ := Jet.secant an.differentiableOn (loc zero) (loc one)
  have eq : |gap (F ∘ A)| = |deriv F t| * |gap A| := by
    unfold gap
    rw [Function.comp_apply,Function.comp_apply,e,abs_mul]
  rw [eq,←mul_assoc, mul_div_cancel_right₀ _ p.ne']
  exact fun x hx => est x hx t ht

end CutOverlaps.History.Cylinder
