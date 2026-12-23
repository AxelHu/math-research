import CutOverlaps.HistoryOrientEdge

/-! A frame bound for any pair of points, at one resolution.
The same large mesh extension can be used at every level. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Step.Plane
open DistinctPressure.PacketGain.Clock (Inspect light light_pair light_mass
  light_meas pay_heavy multiplier multiplier_nn split_period)
variable {X Y S : Type}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {N L m k F A u e J : ℕ} {a h η β δ ε c : ℝ}

variable (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

variable {y : Y → ℂ} {d : Bool → Y → ℂ}

structure Frame (y : Y → ℂ) (d : Bool → Y → ℂ) (a h : ℝ) : Prop where
  area : ∀ i j, a * dist (y j) (y i) ^ 2 ≤
    |Step.detPlane (d false j - d false i) (d true j - d true i)|
  bound : ∀ b i j, dist (d b j) (d b i) ≤ h * dist (y j) (y i)

abbrev Choice (a h η : ℝ) (F : ℕ) := Settings (a*period F^2) (h*2) η 1

def Ready (M : Choice a h η F) (A e : ℕ) :=
  period A ≤ M.β ∧ M.β ≤ 2*period A ∧ h*2*period (F+e) ≤ M.γ/8

theorem room_for (M : Choice a h η F) (ph : 0 < h) : ∃ A e : ℕ, Ready M A e := by
  obtain ⟨A,hi,lo⟩ := GateGrowth.offset M.start M.early
  obtain ⟨e,tiny⟩ := GateGrowth.dyadic (div_pos
    (div_pos M.pos (by norm_num : (0:ℝ) < 8)) (show 0 < h*2 by positivity))
  refine ⟨A,e,hi,lo,?_⟩
  rw [mul_comm (h*2)]
  exact (le_div_iff₀ (by positivity : 0 < h*2)).mp
    ((show period (F+e) ≤ period e from tolerance_anti
      (by exact_mod_cast Nat.le_add_left e F)).trans tiny)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]

theorem Frame.select (geom : Frame y d a h) (M : Choice a h η F)
    (pa : 0 < a) (ph : 0 < h) (pe : 0 < η)
    (fit : Ready M A e) (le : u ≤ N) (level : M.K ≤ N-u)
    (signal : η ≤ contrast μ x (2^(N-u))) {i j : Y}
    (lo : period (u+A+F) < dist (y j) (y i))
    (hi : dist (y j) (y i) ≤ 2*period (u+A)) :
    ∃ b, Distinguishes μ x N M.γ (period (u+A)) (d b i) (d b j) := by
  have upper : period (u+A) ≤ M.β*period u := by
    rw [split_period,mul_comm]
    exact mul_le_mul_of_nonneg_right fit.1 (period_pos _).le
  have lower : M.β*period u ≤ 2^1 * period (u+A) := by
    rw [pow_one,split_period]
    linarith only [mul_le_mul_of_nonneg_right fit.2.1 (period_pos u).le]
  have size (b) : ‖d b j-d b i‖ ≤ h*2*period (u+A) := by
    rw [←dist_eq_norm,mul_assoc]
    exact (geom.bound _ _ _).trans (mul_le_mul_of_nonneg_left hi ph.le)
  have scale : period u / period N = ((2^(N-u):ℕ):ℝ) := by
    rw [div_eq_iff (period_pos N).ne']
    push_cast
    rw [DistinctPressure.PacketGain.Clock.shift_period (Nat.sub_le _ _),
      Nat.sub_sub_self le]
  have price : a*period F^2 * period (u+A)^2 ≤ a*dist (y j) (y i)^2 := by
    rw [mul_assoc,←mul_pow,mul_comm (period F),←split_period]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (period_pos _).le lo.le _) pa.le
  have enough := period_pos F
  have fine : 4 ≤ η/4*((2^(N-u):ℕ):ℝ) ∧ 4 ≤ M.γ/4*((2^(N-u):ℕ):ℝ) := by
    push_cast
    exact M.fine _ level
  rcases choose μ x M (by positivity) (by positivity) pe (by positivity)
      (period_pos u) scale fine lower upper (price.trans (geom.area i j)) (size false) (size true)
      signal with one|two
  · exact ⟨false,one⟩
  · exact ⟨true,two⟩

theorem Frame.close (geom : Frame y d a h) (M : Choice a h η F) (ph : 0 < h)
    (fit : Ready M A e) (b : Bool) {i j : Y} (small : dist (y j) (y i) ≤ 2*period (u+A+(F+e))) :
    dist (d b j) (d b i) ≤ M.γ/8 * period (u+A) := by
  refine (geom.bound b i j).trans ((mul_le_mul_of_nonneg_left small ph.le).trans ?_)
  rw [split_period (u+A),mul_comm (period (u+A)),←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right fit.2.2 (period_pos _).le

end CutOverlaps.History.Oriented
