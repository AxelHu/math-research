import CutOverlaps.SignalGridLimit

/-! Arithmetic for a simultaneous linear increase in the number
of records and in the mesh level. -/

noncomputable section
open Filter Topology CutOverlaps
namespace DistinctPressure.PacketGain

theorem rescale {f : ℕ → ℝ} {s : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 s)) (k : ℕ) :
    Tendsto (fun n : ℕ => f (k*n) / n) atTop (𝓝 (k*s)) := by
  rcases k.eq_zero_or_pos with rfl|pos
  · simp only [zero_mul,Nat.cast_zero]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have top : Tendsto (fun n => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n pos) tendsto_id
  apply ((h.comp top).const_mul (k:ℝ)).congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [Nat.cast_mul,← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr pos : (0:ℝ) < k).ne']

theorem gain_slopes {j v : ℕ} {I χ t : ℝ} (pos : 0 < χ) (nt : 0 ≤ t)
    (slack : t < min (j * I) (v * (I/χ))) :
    ∃ β a c : ℝ, 0 < β ∧ β < j ∧ χ < a ∧ c < I ∧ β*a < v ∧ t < β*c := by
  obtain ⟨left,right⟩ := lt_min_iff.mp slack
  have pi := pos_of_mul_pos_right (nt.trans_lt left) (Nat.cast_nonneg _)
  have second : t/I < v/χ := by
    rw [div_lt_iff₀ pi,div_mul_eq_mul_div,mul_div_assoc]
    exact right
  obtain ⟨β,lo,hi⟩ := exists_between (lt_min ((div_lt_iff₀ pi).mpr left) second)
  have bp := (div_nonneg nt pi.le).trans_lt lo
  obtain ⟨bj,bχ⟩ := lt_min_iff.mp hi
  obtain ⟨a,ha,small⟩ := exists_between
    ((lt_div_iff₀' bp).mpr ((lt_div_iff₀ pos).mp bχ))
  obtain ⟨c,hc,cheap⟩ := exists_between
    ((div_lt_iff₀' bp).mpr ((div_lt_iff₀ pi).mp lo))
  exact ⟨β,a,c,bp,bj,ha,cheap,(lt_div_iff₀' bp).mp small,(div_lt_iff₀' bp).mp hc⟩

theorem gain_window {j v : ℕ} {β a c t : ℝ}
    (bp : 0 < β) (pa : 0 < a) (nt : 0 ≤ t) (bj : β < j)
    (small : β*a < v) (large : t < β*c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, k ≤ j*n ∧ (k:ℝ)*a+C ≤ (v*n:ℕ) ∧
      t*n < (k:ℝ)*c-C := by
  have pc := pos_of_mul_pos_right (nt.trans_lt large) bp.le
  filter_upwards [Signal.line bj 1, Signal.line small (a+C), Signal.line large (C+1)]
    with n count room pay
  have lo := Signal.lower β n
  have hi := Signal.upper bp.le n
  refine ⟨Signal.linearLevel β n,?_,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact hi.trans count
  · rw [Nat.cast_mul]
    linarith only [room,mul_le_mul_of_nonneg_right hi pa.le]
  · linarith only [pay,mul_le_mul_of_nonneg_right lo pc.le]

end DistinctPressure.PacketGain
