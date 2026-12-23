import CutOverlaps.GateGrowthSlide
import CutOverlaps.StepPayment

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

variable {X Y S : Type}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (x : X → ℤ) (y : Y → ℝ) {N L m k F A u e : ℕ} {η β δ ε : ℝ}

variable (M : Step.Margins (period F) 1 η 1)

open Topology
theorem dyadic {b : ℝ} (pos : 0 < b) : ∃ a : ℕ, period a ≤ b := by
  have t : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨a,h⟩ := (t.eventually_lt_const pos).exists
  exact ⟨a,by rw [period,Components.tolerance_nat]; exact h.le⟩

theorem offset {b : ℝ} (pos : 0 < b) (hi : b < 1) :
    ∃ a, period a ≤ b ∧ b ≤ 2 * period a := by
  have h := dyadic pos
  let a := Nat.find h
  have e : period a ≤ b := Nat.find_spec h
  cases ha : a with
  | zero =>
    rw [ha,period,Components.tolerance_nat,pow_zero] at e
    exact False.elim (hi.not_ge e)
  | succ k =>
    have low : b ≤ period k := le_of_not_ge
      (Nat.find_min h (by change k < a; omega))
    rw [ha] at e
    exact ⟨k+1,e,by rwa [←Phase.finer]⟩

def room (M : Step.Margins (period F) 1 η 1) (A e : ℕ) :=
  period A ≤ M.β ∧ M.β ≤ 2*period A ∧ period (F+e) ≤ M.ξ

theorem has_room (M : Step.Margins (period F) 1 η 1) : ∃ A e : ℕ, room M A e := by
  obtain ⟨A,hi,lo⟩ := offset M.start M.early
  obtain ⟨e,h⟩ := dyadic M.fresh
  exact ⟨A,e,hi,lo,(show period (F+e) ≤ period e from Components.tolerance_anti
    (by exact_mod_cast Nat.le_add_left e F)).trans h⟩

theorem readable (pe : 0 < η) (fit : room M A e) (le : u ≤ N)
    (level : M.K ≤ N-u) (signal : η ≤ Step.contrast μ x (2^(N-u)))
    {a b : ℝ} (lo : period (u+A+F) < |a-b|) (hi : |a-b| ≤ period (u+A)) :
    ∃ f : ℤ → ℝ, (∀ z, f z ∈ Icc 0 1) ∧
      ∀ p q : ℝ, |p-a| ≤ period (u+A+(F+e)) → |q-b| ≤ period (u+A+(F+e)) →
        M.gain ≤ Step.response μ x f (bin N q) - Step.response μ x f (bin N p) := by
  have upper : period (u+A) ≤ M.β*period u := by
    rw [split_period,mul_comm]
    exact mul_le_mul_of_nonneg_right fit.1 (period_pos _).le
  have lower : M.β*period u ≤ 2^1 * period (u+A) := by
    rw [pow_one,split_period]
    linarith only [mul_le_mul_of_nonneg_right fit.2.1 (period_pos u).le]
  rw [split_period (u+A) F,mul_comm,abs_sub_comm] at lo
  rw [abs_sub_comm,←one_mul (period (u+A))] at hi
  obtain ⟨small,large⟩ := M.position (period_pos _) one_pos le level lower upper lo.le hi
  obtain ⟨f,bound,w⟩ := Step.separate (by positivity) M.pos pe signal _ _ small large
  refine ⟨f,bound,?_⟩
  have eps : period (u+A+(F+e)) ≤ M.ξ * period (u+A) := by
    rw [split_period,mul_comm]
    exact mul_le_mul_of_nonneg_right fit.2.2 (period_pos _).le
  intro p q hp hq
  exact (min_le_left _ _).trans (w _ _ (M.perturb le level upper (hp.trans eps))
    (M.perturb le level upper (hq.trans eps)))

end CutOverlaps.GateGrowth
