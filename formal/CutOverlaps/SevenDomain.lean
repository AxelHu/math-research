import CutOverlaps.SevenRectangle
import CutOverlaps.PairOpenStatement

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

open Metric
def disc := ball (0:ℂ) 3

theorem in_disc : (0:ℂ) ∈ disc := mem_ball_self (by norm_num)

theorem sqrt_bound {z : ℂ} (a : z.re ∈ Icc (0:ℝ) 2) (b : z.im ∈ Icc (0:ℝ) 2) :
    ‖z‖ < 3 := by
  have h : ‖z‖^2 < 3^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [a.1,a.2,b.1,b.2]
  nlinarith

theorem inside : carpet ⊆ disc := by
  intro z hz
  rw [disc,mem_ball,dist_zero_right]
  have h := cantorSet_subset_unitInterval hz.2
  exact sqrt_bound ⟨hz.1.1,hz.1.2.trans (by norm_num)⟩ ⟨h.1,h.2.trans (by norm_num)⟩

theorem range_le (i : Letters) : closure (f i '' disc) ⊆ closedBall (0:ℂ) 2 := by
  refine closure_minimal (image_subset_iff.mpr ?_) isClosed_closedBall
  intro z hz
  have b : ‖digit i‖ < 3 := sqrt_bound (left i) (by
    rcases right i with h|h <;> rw [h] <;> norm_num)
  rw [disc,mem_ball,dist_zero_right] at hz
  change f i z ∈ closedBall (0:ℂ) 2
  rw [mem_closedBall,dist_zero_right,f,norm_div]
  norm_num
  linarith only [norm_add_le z (digit i),hz,b]

theorem no_fixed (z : ℂ) (fixed : ∀ i, six i z = z) : False := by
  have e : f (some (0,0)) z = f (some (1,0)) z :=
    (fixed (0,0)).trans (fixed (1,0)).symm
  have h := congrArg Complex.re e
  rw [(components _ _).1,(components _ _).1,rect,rect] at h
  norm_num at h

theorem system {A : Type*} (ι : A → Letters) (spec : ∀ i, ∃ a, ι a = some i) :
    OpenFamily disc (fun i => f (ι i)) := by
  refine OpenFamily.of_data isOpen_ball
    ((convex_ball _ _).isConnected ⟨0,in_disc⟩) ?_ ?_ ?_ ?_ ?_
  · intro i
    unfold f
    fun_prop
  · intro i u _ v _ h
    exact add_right_cancel ((div_left_inj' (by norm_num : (3:ℂ) ≠ 0)).mp h)
  · intro i
    exact (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset isClosed_closure (range_le (ι i))
  · intro i
    exact (range_le (ι i)).trans (closedBall_subset_ball (by norm_num))
  rintro ⟨z,_,fix⟩
  apply no_fixed z
  intro i
  obtain ⟨a,ha⟩ := spec i
  rw [six,←ha]
  exact fix a

theorem full : OpenFamily disc f := system id fun i => ⟨some i,rfl⟩
theorem grid : OpenFamily disc six := system some fun i => ⟨i,rfl⟩

theorem large_core : Core full carpet :=
  ⟨compact_carpet,⟨0,origin⟩,inside,into,by
    intro z hz
    obtain ⟨i,h⟩ := covers hz
    exact ⟨some i,h⟩⟩

theorem small_core : Core grid carpet :=
  ⟨compact_carpet,⟨0,origin⟩,inside,fun i => into (some i),fun _ => covers⟩

end CutOverlaps.Seven
