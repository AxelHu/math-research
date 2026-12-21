import CutOverlaps.SignalSchedule

/-! Arbitrarily cheap starting reports and linearly accurate
tests give ordinary exponential reports at every fixed exponent.
Canonical components yield a single vanishing error sequence. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Signal.Protocol
open Components Grid Phase

variable {A M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Monoid M] [MetricSpace M]
    {f : A → M} {p : Process A} {L : ℕ} {S ε : ℝ} (h : Protocol f p S)

include h in
theorem budget (hl : 0 < L) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∃ P : Cells (Path A),
      Accurate f n P (period (L*n)) ∧ entropyOf p P ≤ (S+ε)*n := by
  obtain ⟨m,a,β,err,ha,hb,lim,tables⟩ := h L hl _ (half_pos pos)
  have cost : 0 ≤ symbolBits (Fintype.card A) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))) log_two_pos.le
  obtain ⟨k,depth⟩ := band_depth ha L
  obtain ⟨δ,live,usage⟩ := linear_budget ha (pow_pos hb m) (half_pos pos) cost lim k
  filter_upwards [tables,usage,eventually_gt_atTop 0] with n ready price hn
  have le := scheduled ready ha hb (mul_pos live (Nat.cast_pos.mpr hn))
    (depth n) price.1 price.2
  rwa [add_assoc,add_halves] at le

include h in
theorem canonical (B : ℕ) :
    Tendsto (First.excess (fun n => entropyOf p (Components.ordinary f B n)) S)
      atTop (𝓝 0) := by
  obtain ⟨A₀,large⟩ := exists_nat_gt ((B:ℝ) + 1 + symbolBits (Fintype.card A))
  have enough := large.le.trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ A₀))
  refine tendsto_order.mpr ⟨fun _ lt => Eventually.of_forall fun _ =>
    lt.trans_le (le_max_left _ _),?_⟩
  intro δ pos
  filter_upwards [h.budget (Nat.succ_pos A₀) (half_pos pos),eventually_ge_atTop 1]
    with n ready hn
  obtain ⟨P,acc,cost⟩ := ready
  have ref : P.refines (Components.ordinary f B n) :=
    fun x y same => report_link ((acc y x same).trans (linear_gap hn enough))
  have pay := (div_le_iff₀ (show (0:ℝ) < n by positivity)).mpr
    ((entropy_refinement p ref).trans cost)
  exact max_lt pos (by dsimp; linarith only [pay,pos])

include h in
theorem ordinary : OrdinaryReports f p S := by
  intro B _
  refine ⟨_,h.canonical B,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨Components.ordinary f B n,?_,First.excess_bound (fun m => entropyOf p (Components.ordinary f B m)) S hn⟩
  exact fun x y hy => (ordinary_accurate f B n x y hy).trans
    (tolerance_anti (Nat.cast_le.mpr (Nat.le_succ _)))

end CutOverlaps.Signal.Protocol
