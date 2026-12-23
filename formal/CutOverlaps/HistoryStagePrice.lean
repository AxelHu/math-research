import CutOverlaps.HistoryStageSlot

/-! An explicit cost for the auxiliary signed logarithmic labels.
No exceptional records or estimates depending on row length. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}

def feeStamp (m : ℕ) := (Real.log 2 + 4 * Real.log (m+1)) / Real.log 2

theorem stamp_cost (q : Source K) (tag : q.A → Stamp m) :
    Dictionary.price q.ν tag ≤ feeStamp m := by
  refine (Route.choices q.ν tag).trans_eq ?_
  simp only [feeStamp,Stamp,Bin,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  ring

theorem stamp_small {τ : ℝ} (p : 0 < τ) :
    ∀ᶠ m : ℕ in atTop, feeStamp m ≤ τ*m := by
  have p2 := Pressure.log_two_pos
  have high : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let ε := τ * Real.log 2 / 16
  have pos : 0 < ε := by unfold ε; positivity
  have little := high.eventually (Real.isLittleO_log_id_atTop.bound pos)
  filter_upwards [little,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/τ))] with m h big le
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast big
  have lt : 0 ≤ (m:ℝ)+1 := by positivity
  change ‖Real.log ((m:ℝ)+1)‖ ≤ ε * ‖(m:ℝ)+1‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg lt] at h
  have small := ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_left (show (m:ℝ)+1 ≤ 2*m by linarith only [m1]) pos.le)
  have lo := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp le) p2.le
  unfold ε at small
  exact (div_le_iff₀ p2).mpr (by linarith only [small,lo])

end CutOverlaps.History.Cylinder
