import CutOverlaps.PlaceSelectWatchWindow
import CutOverlaps.PacketGainFullCount

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure DistinctPressure.PacketGain TestGeometry
variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

local notation "run" => RealMultipliers.word φ

variable {v b m V₀ M : ℕ} {t α : ℝ} (d : Disks.Ground F K D I V i r)

def Contracts (φ : A → ℂ → ℂ) (I : Set ℂ) (b : ℕ) :=
  ∀ i, ∀ z ∈ I, ‖deriv (q.map φ i) z‖ ≤ period b

def Spread (n : ℕ) (α : ℝ) (b : ℕ) :=
  ∀ v : ℕ, ∀ z : ℂ,
    (q.seedLaw p).real {y | dist (y:ℂ) z ≤ period v} ≤ tolerance (α*v-b*n)

include d in
theorem row_cost (h : q.Contracts φ I b) (w : Word q.R l) {z : ℂ} (hz : z ∈ I) :
    ‖deriv (run (q.row w)) z‖ ≤ period (l*b) := by
  induction l with
  | zero =>
    simp only [row,List.ofFn_zero,List.flatten_nil,RealMultipliers.word,
      deriv_id,norm_one,Nat.zero_mul,period,Nat.cast_zero,tolerance,neg_zero,Real.rpow_zero,
      le_refl]
  | succ l ih =>
    let y := fun i : Fin l => w i.succ
    have eq : q.row w = q.word (w 0) ++ q.row y := by
      rw [row,List.ofFn_succ,List.flatten_cons]
      rfl
    rw [eq,Lens.chain d _ _ hz,norm_mul,Nat.succ_mul,Nat.add_comm (l*b) b,Probe.period_sum]
    exact mul_le_mul (h (w 0) _ (d.stays _ hz)) (ih y) (norm_nonneg _) (period_pos _).le

include d in
theorem coupled (thin : ∀ w : Word q.R l, Locate.size d (q.row w) ≤ period (v+2))
    (power : ∀ z : ℂ, (q.seedLaw d.base).real {y | dist (y:ℂ) z ≤ period v} ≤ t) :
    Locate.Power (q.roll l) (fun w => run (q.row w) 0) (v+2) t := by
  intro z
  let S := {y : K | dist (y:ℂ) z ≤ period v}
  have ms : MeasurableSet S := measurable_subtype_coe measurableSet_closedBall
  have le : (q.seedLaw d.base).real S ≤ t := power z
  rw [← (q.seed_map d.base).measureReal_preimage ms.nullMeasurableSet] at le
  rw [← (q.roll_map l).measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans le
  intro w hw
  change dist (q.point φ w) z ≤ period v
  change dist (run (q.row (block 0 l w)) 0) z < 2*period (v+2) at hw
  have span := Locate.center d (q.row (block 0 l w)) (q.point_mem d.base (shift l w))
  rw [q.split d.base] at span
  refine (dist_triangle _ _ _).trans (add_le_add span hw.le |>.trans ?_)
  have limit := thin (block 0 l w)
  have h := Locate.pay (k := 2) (l := v) (m := v+2) (by omega)
  norm_num at h
  linarith only [limit,h,period_pos (v+2)]

end Pack

end CutOverlaps.History.Sets
