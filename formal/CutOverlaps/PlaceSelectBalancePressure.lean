import CutOverlaps.PlaceSelectBalancePeak

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

theorem peak [Fintype A] [Nonempty A] (c : Core F K) (hs : 0 ≤ s)
    (g : 0 < pressure K F s) : ∃ d p, Peak F s d p := by
  let b := pressure K F s * Real.log 2
  let d := (b / 4) / Fintype.card A
  have hb : 0 < b := mul_pos g log_two_pos
  have k : 0 < (Fintype.card A:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := by unfold d; positivity
  have equal : d * Fintype.card A = b / 4 := div_mul_cancel₀ _ k.ne'
  refine ⟨d,peak_of_eligible hs hd (p:=b/2) ?_ (by rw [equal]; linarith)⟩
  intro N
  obtain ⟨n,le,m⟩ := ((sublinear (Fintype.card A) (show 0 < b/4 by positivity)).and
    (eventually_ge_atTop (N+1))).exists
  have nz : 0 < n := by omega
  obtain ⟨W,w,h,len,gain⟩ := typical c s n
  refine ⟨W,w,h,by omega,?_⟩
  have upper := Real.log_le_log (c.Z_pos _ _) gain
  rw [Real.log_mul (lt_of_lt_of_le (by norm_num) (loss_ge _ _)).ne'
    (mul_pos h.pos (Real.rpow_pos_of_pos (norm_pos _ _) _)).ne',h.log_mass] at upper
  have lower : b*n ≤ Real.log (Z K F s n) := by
    rw [show b*n = pressure K F s * n * Real.log 2 by unfold b;ring]
    exact (le_div_iff₀ log_two_pos).mp (c.level_gain hs nz)
  rw [score,len]
  have live := mul_pos hb (Nat.cast_pos.mpr nz : (0:ℝ) < n)
  linarith [mul_nonneg hd.le (energy_nonneg w)]

end Balance

end CutOverlaps.History.Sets.Guard
