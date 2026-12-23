import CutOverlaps.ClockPacketCrossings

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open History.Tail (toll toll_nn)
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m b n N J v c : ℕ} {η : ℝ} (D : Distortion.Data G.map Line.segment)

def tollBound (m : ℕ) := m*(rate G+2*toll D)+toll D+1

def lead (G : Generators σ) (N m b c : ℕ) := scaleCap G N * m + b + 2*c + 1

theorem travel (G : Generators σ) (b J : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ (b+1:ℝ)*J ≤ m*rate G := by
  obtain ⟨m,h⟩ := exists_nat_gt (((b:ℝ)+1)*J / rate G)
  exact ⟨m+1,by omega,(div_le_iff₀ (rate_pos G)).mp
    (h.le.trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ _)))⟩

structure Window (D : Distortion.Data G.map Line.segment) (m b J h n : ℕ) : Prop where
  speed : ((b:ℝ)+1)*J ≤ m*rate G
  clock : n ≤ J*h
  budget : tollBound D m ≤ n

namespace Draw
variable (p : Draw r f g s h) (win : Window D m b J h n)
    {i : Fin (s+1)} {w : Word p.Wheel m}

include win in
theorem reaches (hw : w ∈ p.ready m i) (P : Piece G) :
    depth D P r (p.run 0 w) + b*n + 1 ≤ depth D P r (p.run (half h) w) := by
  have hi : ((b:ℝ)+1)*n ≤ m*rate G*h := by
    rw [mul_assoc (m:ℝ)]
    have h₁ := mul_le_mul_of_nonneg_right win.speed (Nat.cast_nonneg (α := ℝ) h)
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr win.clock
    rw [Nat.cast_mul] at h₂
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (b:ℝ)+1)]
  have u := win.budget
  unfold tollBound at u
  linarith only [u,hi,full_sweep D p hw P]

theorem room (P : Piece G) (w : Word q.A m) (hn : 1 ≤ n)
    (le : ∀ a, (r.piece a).length ≤ N*n)
    (small : 2*toll D+1 ≤ n)
    (high : P.cost + lead G N m b c*n ≤ v) :
    depth D P r w + b*n + 2*c + 1 ≤ v := by
  have size : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α := ℝ) c)
  unfold lead at high
  push_cast at high
  linarith only [high,small,h,depth_cost D P r w le]
end Draw

end DistinctPressure.PacketGain.Clock
