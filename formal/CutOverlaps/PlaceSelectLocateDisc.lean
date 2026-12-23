import CutOverlaps.PlaceSelectLensFinal
import CutOverlaps.PacketGainBlDyadic

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

/-- A bound on the modulus throughout a disk controls the complex
oscillation on the half disk. This avoids selecting a logarithm branch. -/
theorem inner (hr : 0 < r) (smooth : DifferentiableOn ℂ f (closedBall x (2*r)))
    (bound : ∀ z ∈ closedBall x (2*r), ‖f z‖ ≤ 2*‖f x‖)
    (hy : dist y x ≤ r) (hz : dist z x ≤ r) :
    ‖f y-f z‖ ≤ (2*‖f x‖/r)*dist y z := by
  have wide (a : ℂ) (ha : a ∈ closedBall x r) :
      closedBall a r ⊆ closedBall x (2*r) := by
    intro w hw
    rw [mem_closedBall] at ha hw ⊢
    exact (dist_triangle w a x).trans (by linarith only [ha,hw])
  have diff (a : ℂ) (ha : a ∈ closedBall x r) : DifferentiableAt ℂ f a :=
    smooth.differentiableAt (Filter.mem_of_superset (closedBall_mem_nhds _ hr) (wide a ha))
  have step (a : ℂ) (ha : a ∈ closedBall x r) : ‖deriv f a‖ ≤ 2*‖f x‖/r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (smooth.diffContOnCl_ball (wide a ha))
      (fun z hz => bound z (wide a ha (sphere_subset_closedBall hz)))
  rw [dist_eq_norm]
  exact (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le diff step
    (mem_closedBall.mpr hz) (mem_closedBall.mpr hy)

/-- Information on a disk around the checkpoint. -/
structure Trace (f : ℂ → ℂ) (x : ℂ) (v k : ℕ) : Prop where
  lower : ∀ j, k*(5+v) ≤ j → period j < ‖f x‖
  live : ∀ y, dist y x ≤ period v → 0 < ‖f y‖
  close : ∀ y z, dist y x ≤ period v → dist z x ≤ period v →
    12*(k:ℝ)*dist y z ≤ period v → ‖f y‖ ≤ 2*‖f z‖
  smooth : DifferentiableOn ℂ f (closedBall x (period v))

theorem Trace.mono (s : Trace f x v k) (le : k ≤ l) : Trace f x v l := by
  refine ⟨fun j h => s.lower j ((Nat.mul_le_mul_right _ le).trans h),s.live,?_,s.smooth⟩
  intro y z hy hz bound
  refine s.close y z hy hz (le_trans ?_ bound)
  gcongr

end Locate

end CutOverlaps.History.Sets
