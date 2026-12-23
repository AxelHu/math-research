import CutOverlaps.PacketGainListProof
import CutOverlaps.AngleLoss

/-! A linear bound on gate loss gives a polynomial prefactor
for the number of derivative bins. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)
open Filter

theorem radial_scaled {x : ℝ} (nn : 0 ≤ C) (size : comparable C ‖x‖ (period k)) :
    |radial x| ≤ 2*C + k := by
  have same : ‖(2:ℝ)^k*x‖ = 2^k * ‖x‖ := by
    rw [norm_mul,norm_pow,Real.norm_eq_abs (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have paid : 2^k * period k = 1 := by
    rw [period,tolerance_nat,one_div,inv_pow,mul_inv_cancel₀ (by positivity)]
  have left : 1 ≤ C*‖(2:ℝ)^k*x‖ := by
    rw [same,mul_left_comm C]
    exact paid.symm.le.trans (mul_le_mul_of_nonneg_left size.2 (by positivity))
  have right : ‖(2:ℝ)^k*x‖ ≤ C := by
    rw [same]
    refine (mul_le_mul_of_nonneg_left size.1 (by positivity : (0:ℝ) ≤ 2^k)).trans_eq ?_
    rw [mul_left_comm,paid,mul_one]
  have both := radial_bound nn left right
  rw [radial_scale (by norm_num : ‖(2:ℝ)‖ = 2) _ left] at both
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp both).1],
    by linarith only [(abs_le.mp both).2,Nat.cast_nonneg (α := ℝ) k]⟩

omit [MeasurableSpace Y] in
theorem Gate.extent (q : Gate f label N V C) (pc : 0 ≤ C) {y : Y} (hy : tail y ∈ Line.segment)
    (g : Γ) : |q.read tail y g| ≤ 2*C+V :=
  (radial_scaled pc (q.scale g (tail y) hy)).trans
    (add_le_add le_rfl (Nat.cast_le.mpr (q.high g)))

theorem period_le_one (n : ℕ) : period n ≤ 1 := by
  rw [period,tolerance_nat]
  exact pow_le_one₀ (by norm_num) (by norm_num)

variable [Fintype Γ] [MeasurableSingletonClass Γ]

omit [MeasurableSpace Y] in
theorem Gate.card (q : Gate f label N V C) (pc : 0 ≤ C) {y : Y} (hy : tail y ∈ Line.segment) :
    (scalar N (q.read tail y)).parts.card * period N ≤ 4*C+2*V+3 := by
  have pos := period_pos N
  let K := ⌈(2*C+V)/period N⌉₊
  have h : 2*C+V ≤ K * period N := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have cap := scalar_card (q.read tail y) (fun g => (q.extent pc hy g).trans h)
  have upper : (K:ℝ) * period N < 2*C+V+period N := by
    have le := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2*C+V)/period N)
    have sharp := mul_lt_mul_of_pos_right le pos
    rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at sharp
    exact sharp
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) pos.le).trans ?_
  push_cast
  linarith only [upper,period_le_one N]

end DistinctPressure.PacketGain.Probe
