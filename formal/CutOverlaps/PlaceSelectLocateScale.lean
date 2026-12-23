import CutOverlaps.PlaceSelectLocateFamily

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ

def attr (φ : A → ℂ → ℂ) (U : List A) := ‖deriv (RealMultipliers.word φ U) 0‖

/-- A Cauchy estimate on the *physical* disk around the origin
compares slopes. No restriction to a real connected interval is needed. -/
theorem cauchy (near : ∀ z ∈ I, dist (run U z) (run W z) ≤ t*d.h) :
    dist (attr φ U) (attr φ W) ≤ t := by
  have disk := d.room.trans d.base.base
  have diff := (F.hol U).differentiableOn.sub (F.hol W).differentiableOn
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (C := t*d.h) d.pos (diff.diffContOnCl_ball disk)
    (fun z hz => by rw [Pi.sub_apply,←dist_eq_norm]; exact near _ (d.room (sphere_subset_closedBall hz)))
  have zero := d.base.base d.origin
  rw [deriv_sub (F.hol U _ zero).differentiableAt (F.hol W _ zero).differentiableAt,
    mul_div_cancel_right₀ _ d.pos.ne'] at h
  exact (dist_norm_norm_le _ _).trans h

theorem slope (high : 2*d.data.maximum ≤ C)
    (lowU : t ≤ attr φ U) (lowW : t ≤ attr φ W)
    (near : ∀ z ∈ I, dist (run U z) (run W z) ≤ t*d.h) (hy : y ∈ I) :
    Probe.comparable C ‖deriv (run U) y‖ (attr φ W) := by
  have step := cauchy d near
  rw [Real.dist_eq,abs_le] at step
  have cmp := d.derivatives U (d.base.sys.sub d.origin) (d.base.sys.sub hy)
  have hM := zero_le_one.trans d.data.large
  constructor
  · refine cmp.upper.trans ?_
    calc
      _ ≤ d.data.maximum*(2*attr φ W) :=
        mul_le_mul_of_nonneg_left (show attr φ U ≤ 2*attr φ W by linarith) hM
      _ = 2*d.data.maximum*attr φ W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right high (norm_nonneg _)
  calc
    _ ≤ 2*attr φ U := by linarith
    _ ≤ 2*(d.data.maximum*‖deriv (run U) y‖) := mul_le_mul_of_nonneg_left cmp.lower (by norm_num)
    _ = 2*d.data.maximum*‖deriv (run U) y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right high (norm_nonneg _)

include d in
theorem attr_top (U : List A) : attr φ U ≤ 1 :=
  (d.slope U (d.base.sys.sub d.origin)).2

end Locate

end CutOverlaps.History.Sets
