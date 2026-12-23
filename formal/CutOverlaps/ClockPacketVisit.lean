import CutOverlaps.ClockPacketTravel
import CutOverlaps.ClockPacketAverage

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

def fraction (m N : ℕ) (η : ℝ) : ℝ :=
  η / (((tick D m : ℝ)+1)*((N:ℝ)+1))

def volume (d m N : ℕ) (η : ℝ) : ℝ :=
  ((1/2 : ℝ)^(d+2))^m * fraction D m N η

omit [Fintype σ] [Nonempty σ] in
theorem volume_pos (d m N : ℕ) (e : 0 < η) : 0 < volume D d m N η := by
  unfold volume fraction
  positivity

theorem Draw.success (p : Draw r f g s h) (win : Window D m b J h n)
    (freq : Frequent q b n η) (e : 0 < η) (hn : 1 ≤ n) (short : h ≤ N*n)
    (le : ∀ a, (r.piece a).length ≤ N*n) (small : 2*toll D+1 ≤ n)
    {d : ℕ} (i : Fin (s+1)) (idx : i.val < d)
    (P : Piece G) (high : P.cost + lead G N m b c*n ≤ v) (T : Set (Word q.A m))
    (keep : ∀ w ∈ p.ready m i, ∀ t j, c ≤ j → Good q η j →
      crossing c (tick D m) v j (depth D P r (p.run t w)) → p.run t w ∈ T) :
    volume D d m N η ≤ (row q m).real T := by
  have pos : 0 ≤ fraction D m N η := by unfold fraction; positivity
  apply le_trans _ (p.pay i T pos ?_)
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one
        (by positivity) (by norm_num : (1/2:ℝ) ≤ 1) (by omega : i.val+2 ≤ d+2)) m) pos
  intro w hw
  let Y := fun t => depth D P r (p.run t w)
  have bound := visit freq Y (one_tick D p hw P) (reaches D p win hw P)
    (room D P _ hn le small high) {t | p.run t w ∈ T} (keep w hw)
  have big : (h:ℝ)+1 ≤ ((N:ℝ)+1)*n := by
    have sh := Nat.cast_le (α := ℝ) |>.mpr short
    rw [Nat.cast_mul] at sh
    linarith only [sh,show (1:ℝ) ≤ n by exact_mod_cast hn]
  apply (mul_le_mul_of_nonneg_left big pos).trans
  rw [fraction,←mul_assoc,←div_div,div_mul_cancel₀ _ (by positivity),
    div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr bound

end DistinctPressure.PacketGain.Clock
