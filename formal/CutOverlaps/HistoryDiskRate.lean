import CutOverlaps.HistoryDiskGeometry

/-! Uniform estimates relative to the derivative at zero. Every
short word has an image disk with the stated dyadic radius. -/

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

open Angles

theorem center : 0 ∈ V := p.base.sys.sub p.origin

theorem boundV (hz : z ∈ V) : ‖z‖ ≤ p.C := p.bound z (p.base.inside hz)

theorem boundI (hz : z ∈ I) : ‖z‖ ≤ p.C := p.bound z (p.base.base hz)

theorem on_zero (w : List A) (ha : a ∈ V) (hb : b ∈ V) :
    dist (RealMultipliers.word φ w b) (RealMultipliers.word φ w a) ≤
        p.data.maximum^2 * ‖deriv (RealMultipliers.word φ w) 0‖ * dist b a ∧
      ‖deriv (RealMultipliers.word φ w) 0‖ * dist b a ≤
        p.data.maximum^2 * dist (RealMultipliers.word φ w b) (RealMultipliers.word φ w a) := by
  have e := p.derivatives w p.center ha
  have M := zero_le_one.trans p.data.large
  obtain ⟨up,lo⟩ := p.lipschitz w ha hb
  constructor
  · refine up.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left e.upper M
  refine (mul_le_mul_of_nonneg_right e.lower dist_nonneg).trans ?_
  rw [sq,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left lo M

theorem image_rate (B : ℕ) :
    ∃ P : ℕ, ∀ n : ℕ, 0 < n → ∀ w : List A, w.length ≤ B*n →
      closedBall (RealMultipliers.word φ w 0) (period (P*n)) ⊆ RealMultipliers.word φ w '' I := by
  have pos := zero_lt_one.trans_le p.data.large
  have rad : 0 < p.h / p.data.maximum / 2 := half_pos (div_pos p.pos pos)
  obtain ⟨Q,tiny⟩ := (Ball.periods_zero.eventually (gt_mem_nhds rad)).exists
  refine ⟨p.P*B+Q,?_⟩
  intro n hn w len
  have b := p.image w p.pos (p.room.trans p.base.sys.sub)
  refine (closedBall_subset_ball ?_).trans (b.trans (image_mono p.room))
  rw [Nat.add_mul,Nat.mul_assoc,period_add]
  have h := (Jet.anti (Nat.mul_le_mul_left p.P len)).trans (p.slope w p.center).1
  have g := (Jet.anti (Nat.le_mul_of_pos_right Q hn)).trans_lt tiny
  refine ((mul_le_mul_of_nonneg_right h (period_pos _).le).trans_lt
    (mul_lt_mul_of_pos_left g (p.large w p.center))).trans_eq ?_
  ring


end Ground

end CutOverlaps.History.Disks
