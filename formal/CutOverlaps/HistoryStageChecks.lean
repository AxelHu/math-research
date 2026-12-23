import CutOverlaps.HistoryStageOneReady
import CutOverlaps.HistoryStageReuseReady
import CutOverlaps.PacketGainReuseClock

/-! The sample index can be any chosen subsequence. The geometry
may request a finer report than is needed for the marker estimate. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}
open Clock

variable {D : ℕ → Type} {p : ℕ → Source K} {N w : ℕ → ℕ}
    {lab : ∀ i, (p i).A → D i} {C : ℕ} {δ τ : ℝ}

theorem row_checks (nonneg : 0 ≤ τ) (le : F ≤ C)
    (geometry : Rows p N w C (τ/5))
    (posterior : ∀ᶠ i in atTop, ∀ {l : ℕ} (R : Word (p i).A l → ℕ),
      report (p i) R (F*l*N i) → FromRight (p i) (lab i) R (δ*l*N i)) :
    RowChecks p N lab δ τ := by
  refine ⟨w,C,geometry,?_⟩
  intro l _
  filter_upwards [posterior] with i test
  intro R close
  have bound := Jet.anti (Nat.mul_le_mul_right (N i) (Nat.mul_le_mul_right l le))
  have pay := test R (fun x y h z hz => (close x y h z hz).trans bound)
  exact pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg l))
    (Nat.cast_nonneg _)))

end CutOverlaps.History.Cylinder
