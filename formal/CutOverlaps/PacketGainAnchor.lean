import CutOverlaps.PacketGainSupport
import CutOverlaps.SignalGridPrice
import CutOverlaps.GridErrors

/-! An exponential report of the old product at a single anchor.
The anchor need not belong to the old stationary support. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ}
    (r : Realized f Line.segment Unit) (p : Process A)

open Phase

omit [MeasurableSingletonClass A] [Nonempty A] in
include r in
theorem distortion (sys : Interval f) : Nonempty (Distortion.Data f Line.segment) :=
  Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward sys.analytic (fun a x hx => (Real.norm_eq_abs _).trans_lt (sys.slope a x hx).2)

variable (d : Distortion.Data f Line.segment)

omit [MeasurableSingletonClass A] in
include d in
theorem anchor_dist {m v : ℕ} {z : ℝ} (hz : z ∈ Line.segment) (w : Path A)
    (small : (v:ℝ) + CutOverlaps.bits (1/(2*d.maximum)) ≤
      Drift.total (shift 1) r.observation.speed m w) :
    dist (composeMaps f m w z) (r.observation.point w : ℝ) ≤ period v / 2 := by
  have mem := r.coded (shift m w)
  have live : Line.segment.Nonempty := ⟨0,origin⟩
  have pp := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower m w mem))
    (pow_nonneg (zero_le_one.trans d.big) m)
  rw [r.observation.exact_sum d live r.contains] at small
  have cost := Presentation.derivative_test (zero_lt_one.trans_le d.large) pp small
  have bound : dist z (r.observation.point (shift m w) : ℝ) ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith only [hz.1,mem.2],by linarith only [hz.2,mem.1]⟩
  rw [← r.observation.word m w, r.system.value]
  exact (d.bilipschitz m w mem hz).1.trans
    ((mul_le_mul cost bound dist_nonneg (div_nonneg (period_pos v).le (by norm_num))).trans_eq (mul_one _))

include d in
theorem uniform_anchor {a η : ℝ} (below : a < r.observation.lyapunov p) (pos : 0 < η) :
    ∃ B : Set (Path A), MeasurableSet B ∧ p.law.real Bᶜ ≤ η ∧
      ∃ C : ℝ, ∀ m v : ℕ, (v:ℝ) + C ≤ m*a → ∀ w ∈ B, ∀ z ∈ Line.segment,
        dist (composeMaps f m w z) (r.observation.point w : ℝ) ≤ period (v+1) / 2 := by
  have live : Line.segment.Nonempty := ⟨0,origin⟩
  obtain ⟨B,mB,price,k,all⟩ := Drift.uniform_lower (p.ergodic (b := 1) one_ne_zero)
    r.observation.measurable_speed (r.observation.integrable_speed d live r.contains p)
    (fun x => (r.observation.speed_range d live r.contains x).2) below pos
  refine ⟨B,mB,price,1 + CutOverlaps.bits (1/(2*d.maximum)) + k,?_⟩
  intro m v h w hw z hz
  apply anchor_dist r d hz
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h,all w hw m]

omit [MeasurableSingletonClass A] [Fintype A] in
theorem anchor_grid {j v : ℕ} {B : Set (Path A)}
    (big : r.observation.coding.bound < (2:ℝ)^j) (mB : MeasurableSet B)
    (Y : Cells (Path A)) (u : Path A → ℝ)
    (report : ∀ x y, y ∈ Y.atPoint x → dist (u x) (u y) ≤ period (v+1))
    (accurate : ∀ w ∈ B, dist (u w) (r.observation.point w : ℝ) ≤ period (v+1)/2) :
    entropyOf p (r.observation.coding.cell 0 v) ≤
      entropyOf p Y + 1 + Presentation.listCost Unit + p.law.real Bᶜ * ((j:ℝ)+v+3) := by
  let P := Y.pair (flag B mB)
  have short : r.observation.coding.shortOn B P 0 v := by
    intro x hx y hy a
    have good : y ∈ B := by simpa only [flag,hx,if_true] using hy.2
    rw [Coding.shift_zero,Coding.shift_zero]
    refine (r.observation.upper x y a).trans ?_
    rw [Subtype.dist_eq]
    have close := dist_triangle4 (r.observation.point x : ℝ) (u x) (u y)
      (r.observation.point y : ℝ)
    rw [dist_comm _ (u x)] at close
    linarith only [close,accurate x hx,accurate y good,report x y hy.1,Phase.finer v]
  have price := r.observation.coding.local_price p big mB short
  rw [Coding.moved_zero,Fintype.card_unit,Nat.cast_one,one_mul] at price
  have cost := Dictionary.Shared.joint p.law (r.observation.coding.cell 0 v) P
  have pair := Dictionary.Shared.pair p.law Y (flag B mB) (blank _)
  have bit := binary_bound p.law _ (blank _) (flag_size mB)
  rw [probReal_univ] at bit
  have e : trivialCells A = blank _ := Cells.ext (fun z => (blank_at z).symm)
  rw [entropyOf,entropyOf,e]
  change entropy _ _ P _ ≤ _ at pair
  linarith only [cost,price,pair,bit]

end DistinctPressure.PacketGain
