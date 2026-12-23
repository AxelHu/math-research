import CutOverlaps.PacketGainAngleLimit

/-! The assertion is uniform in the gate law, all the coarse
cells, the stationary measure and the number of trials. -/

noncomputable section
open Set MeasureTheory CutOverlaps Filter
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase Grid

variable {N B V R K : ℕ} {ε θ α β κ η C T : ℝ}
variable {A : Type*} {f : A → ℝ → ℝ} (d : Distortion.Data f Line.segment)
    (a : Accuracy ε θ) {L : ℝ}


structure Budget (d : Distortion.Data f Line.segment) (a : Accuracy ε θ)
    (C L : ℝ) (N V B R : ℕ) : Prop where
  positive : 0 < N
  room : 1 ≤ a.η*N
  cap : (4*C+2*V+3) * tolerance (a.η*N) ≤ 1
  boxes : ∃ b c : ℕ, 2*d.maximum*C^3 ≤ b ∧ singleCost d C L R ≤ c ∧
    listSize V b B c * tolerance ((1-a.α)*N) ≤ allowance R/R

theorem budgets (pc : 0 ≤ C) (nn : 0 ≤ L) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ V B R : ℕ, 0 < R → (V:ℝ) ≤ T*n →
      B*tolerance (θ*n) ≤ 1 → R*tolerance (a.κ*n) ≤ 1 → Budget d a C L n V B R := by
  obtain ⟨K,size,price⟩ := coefficients d pc L nn
  filter_upwards [a.gate_bound C T pc,a.limit K T,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/a.η))]
    with n cap limit live room
  intro V B R hr time list cand
  exact ⟨live,(div_le_iff₀' a.entropy).mp room,cap V time,K,K*R,size,price R hr,
    limit V B R hr time list cand⟩

variable {Γ Y : Type*} [MeasurableSpace Γ] [Fintype Γ] [MeasurableSingletonClass Γ]
    [MeasurableSpace Y] [Nonempty A] {label : Cells Γ} {γ : Measure Γ}
    {tail : Y → ℝ} {d a}

def Gate.screen (q : Gate f label N V C) (bound : Budget d a C L N V B R)
    (pc : 0 ≤ C) (inside : ∀ y, tail y ∈ Line.segment)
    (rich : ∀ y, (1-a.η)*N ≤ entropy γ univ (scalar N (q.read tail y)) label) :
    Screen γ Y (a.β/2) where
  label := label
  angle y := scalar N (q.read tail y)
  t := (1-a.α)*N
  cap := (1+a.η)*N
  gap := a.height bound.positive
  count y := by
    rw [add_mul,one_mul,tolerance_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (q.card pc (inside y))
      (tolerance_pos _).le).trans bound.cap
  information y := (a.budget bound.room).trans (rich y)

omit [Fintype Γ] [MeasurableSingletonClass Γ] in
theorem Gate.measure_read (q : Gate f label N V C) (meas : Measurable tail) (g : Γ) :
    Measurable (fun y => q.read tail y g) := by
  exact (((measurable_deriv (q.act g)).comp meas).norm.log).div_const _

end DistinctPressure.PacketGain.Probe
