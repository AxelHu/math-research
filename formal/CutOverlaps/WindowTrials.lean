import CutOverlaps.SamplingGeometry
import CutOverlaps.TargetScales

/-! Assemble the same geometric samples in both routes.
At exponent four, the stopping and output resolutions are
precisely the levels in the remote argument. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Grid Phase

universe uX
variable {X : Type uX} {A I ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {ν : ι → Measure (Future A)} {ε η β θ : ℝ}
    {b a N D B : ℕ} {e : Ends p ν ε η} {s : Presentation f I}
    {F V : Cells (Path A)}

theorem Sample.first (u : Sample p s θ ν N N a D β) (d : Setup e N N β)
    (size : width A ≤ D) (large : 4*(D+1) ≤ N) (base : 2*D ≤ B) :
    Nonempty (First.Trial.{uX,_,_,_,_} s θ e N (ordinary f B N) (goal f a N) D β) := by
  obtain ⟨q,high,h,t,w,apart⟩ := first_window f a size large
  have acc : Accurate f N (ordinary f B N) (period (2*(D*N))) := by
    intro x y hy
    refine (ordinary_accurate f B N _ _ hy).trans (tolerance_anti ?_)
    apply Nat.cast_le.mpr
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right N base).trans (Nat.le_succ _)
  obtain ⟨mark,hm,tests⟩ := u.offers d w (ordinary_spelled f B N) acc apart
  exact ⟨⟨u.j,u.choose d,u.n,u.short,by exact_mod_cast u.len,q,high,mark,hm,tests⟩⟩

theorem Sample.remote (u : Sample p s θ ν b N 4 D β) (d : Setup e b N β)
    (size : width A ≤ D) (large : 4*(D+1) ≤ N)
    (word : (words A b).refines F) (acc : Accurate f b F (tolerance (magnitude N / 2)))
    (apart : Apart f b V (tolerance (magnitude N ^ 4))) :
    Nonempty (Phase.Trial.{uX,_,_,_,_} s θ e b N F V D β) := by
  have initial : Accurate f b F (period (2*(D*N))) := by
    intro x y hy
    refine (acc _ _ hy).trans (tolerance_anti ?_)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [growth large]
  have eq : magnitude (4*N) = magnitude N ^ 4 := by
    rw [Nat.mul_comm,magnitude,magnitude,pow_mul]
  have target : magnitude N ^ 4 ≤ magnitude (4*N) + (N:ℝ)*symbolBits (Fintype.card A) := by
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bits_nonnegative A))
  have w := regular_window (by decide : 0 < 4) size large (by unfold magnitude; positivity) target
  obtain ⟨mark,hm,tests⟩ := u.offers d w word initial apart
  have grid : resolution 4 N = fine N := by
    rw [resolution,fine,←pow_mul,Nat.mul_comm]
  rw [grid] at tests
  exact ⟨⟨u.j,u.choose d,u.n,u.short,by exact_mod_cast u.len,mark,hm,tests⟩⟩

end CutOverlaps.Geometric
