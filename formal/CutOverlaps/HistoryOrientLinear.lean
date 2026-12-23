import CutOverlaps.HistoryOrientAxis
import CutOverlaps.HistoryDiskCenter
import CutOverlaps.HistoryScanNewton

/-! The radii are uniform in the outer word. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

namespace LogPair
open Disks
variable (p : LogPair φ V L) (g : Ground F K D I V i r)

include g

theorem lower_slope (U : List A) : p.lo ≤ ‖deriv (p.G U) 0‖ := by
  have hd := (p.analytic U 0 g.center).differentiableAt
  have conv : Tendsto (fun z => ‖dslope (p.G U) 0 z‖) (𝓝[≠] (0:ℂ))
      (𝓝 ‖deriv (p.G U) 0‖) := by
    rw [← dslope_same]
    exact ((continuousAt_dslope_same.mpr hd).norm.tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto conv ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds (0:ℂ) g.pos)] with z hz hin
  have nz : z ≠ 0 := hz
  have h := (p.metric U z (g.margin _ g.origin hin) _ g.center).1
  rw [dist_eq_norm (p.G U z),Scan.Newton.same,norm_mul,←dist_eq_norm,mul_comm p.lo] at h
  exact le_of_mul_le_mul_left h (dist_pos.mpr nz)

theorem linear (pos : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ U, ∀ z ∈ ball (0:ℂ) ρ, ∀ w ∈ ball (0:ℂ) ρ,
      ‖p.G U z-p.G U w-(z-w)*deriv (p.G U) 0‖ ≤ ε * p.lo * dist z w := by
  let t := changeRate g.h p.C
  have tending : Tendsto (fun z : ℂ => ‖z‖*t+‖z‖*t) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.mul continuous_const).add
      (continuous_norm.mul continuous_const) :
      Continuous (fun z : ℂ => ‖z‖*t+‖z‖*t)).continuousAt.tendsto (x := 0)
  obtain ⟨ρ,pr,close⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0:ℂ) (half_pos g.pos))
      (tending.eventually (gt_mem_nhds (mul_pos pos p.pos))))
  refine ⟨ρ,pr,fun U z hz w hw => ?_⟩
  have sub : ball (0:ℂ) g.h ⊆ V := ball_subset_closedBall.trans (g.margin _ g.origin)
  have b : Bound (p.G U) 0 g.h p.C := ⟨g.pos,
    (p.analytic U).differentiableOn.mono sub,fun _ hy => p.bound _ _ (sub hy)⟩
  let R := fun x => p.G U x - x * deriv (p.G U) 0
  have rule (x : ℂ) (hx : x ∈ ball (0:ℂ) ρ) :
      HasDerivAt R (deriv (p.G U) x - deriv (p.G U) 0) x := by
    have hv := sub (ball_subset_ball (half_lt_self g.pos).le (close hx).1)
    have h := (p.analytic U _ hv).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' x).mul_const (deriv (p.G U) 0))
    rwa [one_mul] at h
  have bound (x : ℂ) (hx : x ∈ ball (0:ℂ) ρ) : ‖deriv R x‖ ≤ ε*p.lo := by
    have tiny := mem_ball.mp (close hx).1
    rw [dist_zero_right] at tiny
    obtain ⟨l,r⟩ := b.shift tiny
    rw [(rule x hx).deriv]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (dslope (p.G U) 0 x) _).trans ?_
    rw [norm_sub_rev (deriv (p.G U) x)]
    exact (add_le_add l r).trans (le_of_lt (close hx).2)
  have estimate := (convex_ball (0:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (rule x hx).differentiableAt) bound hw hz
  rw [show p.G U z-p.G U w-(z-w)*deriv (p.G U) 0 = R z - R w by unfold R;ring,dist_eq_norm]
  exact estimate

end LogPair

end CutOverlaps.History.Oriented
