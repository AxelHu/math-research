import CutOverlaps.PacketGainCoordinates

/-! Information in the first j n records about the point at v n bits.
Both rates grow linearly, including at their crossover. The process
may be any stationary cut source, not necessarily independent. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ}
    (r : Realized f Line.segment Unit) (p : Process A)

open Phase

open Filter Topology

theorem two_caps (j v : ℕ) :
    Chunk.gain p (location r v) j ≤
      min ((seen r).pointInfo p j) (entropyOf p (location r v)) := by
  refine le_min ?_ (cmi_le_entropy _ _ _ _)
  rw [Chunk.gain, cmi_symm, cmi, pair_trivial]
  exact sub_le_sub_left ((seen r).alone_read p _ (grid r.core v)) _

theorem scaled_gain (sys : Interval f) (j v : ℕ) :
    Tendsto (fun n : ℕ => Chunk.gain p (location r (v*n)) (j*n) / n) atTop
      (𝓝 (min (j * r.observation.projectionEntropy p) (v * r.observation.ratio p))) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    by_cases hn : t < 0
    · exact Eventually.of_forall fun _ =>
        hn.trans_le (div_nonneg (cmi_nonneg _ _ _ _) (Nat.cast_nonneg _))
    obtain ⟨d⟩ := distortion r sys
    have live : Line.segment.Nonempty := ⟨0,origin⟩
    have pos := r.observation.lyapunov_positive d live r.contains p
    obtain ⟨β,a,c,bp,bj,ha,hc,small,large⟩ := gain_slopes pos (not_lt.mp hn) ht
    obtain ⟨C,step⟩ := (actual r).affine_gain d live r.contains p ha hc
    filter_upwards [gain_window bp (pos.trans ha) (not_lt.mp hn) bj small large C,
      eventually_gt_atTop 0] with n data positive
    obtain ⟨k,le,room,pay⟩ := data
    apply (lt_div_iff₀ (Nat.cast_pos.mpr positive : (0:ℝ) < n)).mpr
    rw [← actual_grid]
    exact pay.trans_le ((step k _ room).trans (Chunk.monotone p _ le))
  · intro t ht
    have lim := (scaled_info r p j).min (scaled_entropy r p sys v)
    filter_upwards [lim.eventually (gt_mem_nhds ht)] with n bound
    exact lt_of_le_of_lt (le_min
      (div_le_div_of_nonneg_right ((two_caps r p (j*n) (v*n)).trans (min_le_left _ _))
        (Nat.cast_nonneg n))
      (div_le_div_of_nonneg_right ((two_caps r p (j*n) (v*n)).trans (min_le_right _ _))
        (Nat.cast_nonneg n))) bound

end DistinctPressure.PacketGain
