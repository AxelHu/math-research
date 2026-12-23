import CutOverlaps.PlaceSelectSpliceConstruct
import CutOverlaps.PacketGainSlopes
import CutOverlaps.SignalGridPrice
import CutOverlaps.GridErrors

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure.PacketGain

variable (q : Pack A) variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable (d : Distortion.Data (q.map φ) I)

local notation "s" => Realized.observation (q.model p)
local notation "P" => Line.bernoulli q.ν

/-- Evaluate the row at one arbitrary anchor. The diameter of the whole core
enters only in the additive speed allowance, independent of the report. -/
theorem anchor_bound {v : ℕ} {z : ℂ} (hz : z ∈ I) (w : Path q.R)
    {U : ℝ} (pos : 0 < U) (cap : ∀ x ∈ I, ∀ y ∈ I, dist x y ≤ U)
    (small : (v:ℝ) + bits (1/(2*(d.maximum * U))) ≤
      Drift.total (shift 1) (s).speed m w) :
    dist (composeMaps (q.map φ) m w z) ((s).point w : ℂ) ≤ period v / 2 := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  have mem := (q.model p).coded (shift m w)
  have pp := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower m w mem))
    (pow_nonneg (zero_le_one.trans d.big) m)
  rw [(s).exact_sum d p.conn.nonempty (q.model p).contains] at small
  have cost := Presentation.derivative_test (mul_pos (zero_lt_one.trans_le d.large) pos) pp small
  have bound := cap _ hz _ mem
  rw [← (s).word m w, (q.model p).system.value]
  exact (d.bilipschitz m w mem hz).1.trans ((mul_le_mul_of_nonneg_left bound
    (mul_nonneg (zero_le_one.trans d.large) pp.le)).trans
      ((mul_right_comm _ _ _).le.trans cost))

include d in
theorem anchors {a η : ℝ} (below : a < (s).lyapunov P) (pos : 0 < η) :
    ∃ B : Set (Path q.R), MeasurableSet B ∧ q.paths.real Bᶜ ≤ η ∧
      ∃ C : ℝ, ∀ m v : ℕ, (v:ℝ) + C ≤ m*a → ∀ w ∈ B, ∀ z ∈ I,
        dist (composeMaps (q.map φ) m w z) ((s).point w : ℂ) ≤ period (v+1) / 2 := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  obtain ⟨R,cap⟩ := Metric.isBounded_iff.mp p.compact.isBounded
  let U := max R 1
  have hU : 0 < U := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨B,mB,price,k,all⟩ := Drift.uniform_lower ((P).ergodic (b := 1) one_ne_zero)
    (s).measurable_speed ((s).integrable_speed d p.conn.nonempty (q.model p).contains P)
    (fun x => ((s).speed_range d p.conn.nonempty (q.model p).contains x).2) below pos
  refine ⟨B,mB,price,1 + bits (1/(2*(d.maximum * U))) + k,?_⟩
  intro m v h w hw z hz
  apply q.anchor_bound p d hz w hU (fun _ hx _ hy => (cap hx hy).trans (le_max_left _ _))
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h,all w hw m]

end Pack

end CutOverlaps.History.Sets
