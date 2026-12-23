import CutOverlaps.HistoryTrialPlan

/-! The choice of λ (L₀) and the dilation factor of the long row
precedes the choice of the separated alphabet. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

theorem cover {e : ℝ} (err : 0 < e) (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ e*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (x/e))] with n hn
  exact (div_le_iff₀' err).mp hn

theorem choose_scale (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (hd : 0 < (dimH K).toReal) (pos : 0 < ε) {θ δ e : ℝ}
    (acc : Probe.Accuracy (ε/10) θ) (err : 0 < e)
    (B₀ C H M : ℕ) (active : 0 < M) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ H ≤ L₀ ∧
      (G.family.system.letters.card:ℝ) ≤ acc.κ*L₀ ∧
      C ≤ size B₀ M L₀ ∧ H ≤ size B₀ M L₀ ∧
      12*C*δ ≤ e * size B₀ M L₀ ∧
      Nonempty (LongRow.Scheme G K acc H (10*M) (size B₀ M L₀)) := by
  have grow : Tendsto (size B₀ M) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => (Nat.le_mul_of_pos_left n
      (show 0 < 6*M from by positivity)).trans (Nat.le_add_left _ _)) tendsto_id
  have schemes := LongRow.select acc analytic hd pos H (10*M)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop H,
    cover acc.room G.family.system.letters.card,
    grow.eventually (eventually_ge_atTop C),grow.eventually (eventually_ge_atTop H),
    grow.eventually (cover err (12*C*δ)),grow.eventually schemes] with L₀ long large
      cap paid full cost scheme
  exact ⟨long,large,cap,paid,full,cost,scheme⟩

theorem choose_rate {d : ℝ} (hd : 0 < d) (pos : 0 < ε)
    (W : ℕ) (hW : 0 < W) :
    ∃ a : ℝ, d/2 < a ∧ a < d ∧ (d-a)*W ≤ ε := by
  have w : 0 < (W:ℝ) := by positivity
  obtain ⟨a,ha,lt⟩ := exists_between (max_lt (half_lt_self hd)
    (sub_lt_self d (div_pos pos w)))
  obtain ⟨high,slack⟩ := max_lt_iff.mp ha
  exact ⟨a,high,lt,(le_div_iff₀ w).mp (by linarith only [slack])⟩

theorem link_bound {J : ℕ} (D : Distortion.Data G.map Line.segment)
    (L : Bool → Piece G) (T : Fin J → Piece G) :
    ∃ b : ℕ, ∀ x, Tail.charge D (Gate.link L T x) ≤ b := by
  let h := fun x => ⌈Tail.charge D (Gate.link L T x)⌉₊
  refine ⟨Finset.univ.sup h,fun i => Nat.ceil_le.mp ?_⟩
  exact Finset.le_sup (f := h) (Finset.mem_univ i)

end CutOverlaps.History.Trial
