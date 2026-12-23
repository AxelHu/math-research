import CutOverlaps.HistoryDiskGround
import AnalyticOverlaps.FieldLift

/-! Two-point estimates and a geometric disk in the image.
The input disk can be much smaller than the observation set. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

namespace Ground
variable (p : Ground F K D I V i q)
include p

theorem weak (w : List A) (ha : a ∈ V) (hb : b ∈ V) :
    dist (RealMultipliers.word φ w a) (RealMultipliers.word φ w b) ≤ dist a b := by
  induction w with
  | nil => exact le_rfl
  | cons j w ih =>
    exact (p.base.sys.weak j (p.wide w ha) (p.wide w hb)).trans ih

theorem lipschitz (w : List A) (ha : a ∈ V) (hb : b ∈ V) :
    dist (RealMultipliers.word φ w b) (RealMultipliers.word φ w a) ≤
        p.data.maximum * ‖deriv (RealMultipliers.word φ w) a‖ * dist b a ∧
      ‖deriv (RealMultipliers.word φ w) a‖ * dist b a ≤
        p.data.maximum * dist (RealMultipliers.word φ w b) (RealMultipliers.word φ w a) := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  exact p.data.bilipschitz w.length (extend v) ha hb

theorem derivatives (w : List A) (ha : a ∈ V) (hb : b ∈ V) :
    Estimate (deriv (RealMultipliers.word φ w) b) (deriv (RealMultipliers.word φ w) a)
      p.data.maximum p.data.loss (dist b a) := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  exact p.data.derivatives w.length (extend v) ha hb

theorem quadratic (w : List A) (ha : a ∈ V) (hb : b ∈ V) :
    ‖RealMultipliers.word φ w b - RealMultipliers.word φ w a -
        (b-a)*deriv (RealMultipliers.word φ w) a‖ ≤
      p.data.loss * dist b a ^ 2 * ‖deriv (RealMultipliers.word φ w) a‖ := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  exact p.data.quadratic w.length (extend v) ha hb

theorem large (w : List A) (ha : a ∈ V) :
    0 < ‖deriv (RealMultipliers.word φ w) a‖ :=
  (period_pos _).trans_le (p.slope w ha).1

theorem image (w : List A) (pos : 0 < r) (sub : closedBall a r ⊆ V) :
    ball (RealMultipliers.word φ w a)
      ((‖deriv (RealMultipliers.word φ w) a‖*r / p.data.maximum) / 2)
      ⊆ RealMultipliers.word φ w '' closedBall a r := by
  have ha := sub (mem_closedBall_self pos.le)
  have hd := (F.hol w).differentiableOn.diffContOnCl_ball (sub.trans p.base.inside)
  have right : ∃ᶠ z in 𝓝 a, RealMultipliers.word φ w z ≠ RealMultipliers.word φ w a := by
    by_contra! bad
    have eq : RealMultipliers.word φ w =ᶠ[𝓝 a] fun _ => RealMultipliers.word φ w a := bad
    exact norm_pos_iff.mp (p.large w ha) (eq.deriv_eq.trans (deriv_const _ _))
  refine hd.ball_subset_image_closedBall pos ?_ right
  intro z hz
  rw [←dist_eq_norm,div_le_iff₀ (zero_lt_one.trans_le p.data.large),mul_comm (dist _ _)]
  simpa only [mem_sphere.mp hz] using (p.lipschitz w ha (sub (sphere_subset_closedBall hz))).2


end Ground

end CutOverlaps.History.Disks
