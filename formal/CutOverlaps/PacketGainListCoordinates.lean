import CutOverlaps.PacketGainListCompatible

/-! The comparison scale is the value at the left endpoint,
divided by a single positive number shared by the coarse cell.
The logarithmic localization estimate on the whole interval
gives both comparability and stability of each discrepancy. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)

variable {I : Type*} {s a b : ℝ} {F : I → ℝ → ℝ} {i j : I}

def coordinate (F : I → ℝ → ℝ) (s : ℝ) (i : I) := F i 0 / s

theorem coord_gap (F : I → ℝ → ℝ) (i j : I) (pos : 0 < s) :
    discrepancy (F j) (F i) 0 = s * dist (coordinate F s i) (coordinate F s j) := by
  rw [discrepancy,dist_comm,coordinate,coordinate,Real.dist_eq,Real.dist_eq,
    ← sub_div,abs_div,abs_of_pos pos,mul_div_cancel₀ _ pos.ne']

theorem upper_of_log (ha : 0 < a) (hb : 0 < b) (rate : (2:ℝ)^L ≤ C)
    (info : radial a - radial b ≤ L) : a ≤ C*b := by
  have pc := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le rate
  rw [radial,radial,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb,
    ← sub_div,div_le_iff₀ log_two_pos] at info
  have high := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) rate
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at high
  rw [← Real.log_le_log_iff ha (mul_pos pc hb),Real.log_mul pc.ne' hb.ne']
  linarith only [info,high]

structure Localized (J P : ℝ → ℝ) (L : ℝ) : Prop where
  live : ∀ y ∈ Line.segment, 0 < discrepancy J P y
  stable : ∀ y ∈ Line.segment, ∀ z ∈ Line.segment,
    |radial (discrepancy J P y) - radial (discrepancy J P z)| ≤ L*dist y z

theorem Localized.bounds (p : Localized (F j) (F i) L) {y : ℝ}
    (hy : y ∈ Line.segment) (pos : 0 < s) (nn : 0 ≤ L) (rate : (2:ℝ)^L ≤ C) :
    comparable C (discrepancy (F j) (F i) y) (s * dist (coordinate F s i) (coordinate F s j)) := by
  rw [← coord_gap F i j pos]
  have under : dist y 0 ≤ 1 := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1]; exact hy.2
  have orig : (0:ℝ) ∈ Line.segment := ⟨le_rfl,zero_le_one⟩
  have bound := (p.stable y hy 0 orig).trans (mul_le_of_le_one_right nn under)
  have one := p.live y hy
  have two := p.live 0 orig
  exact ⟨upper_of_log one two rate (abs_le.mp bound).2,
    upper_of_log two one rate (by linarith only [(abs_le.mp bound).1])⟩

theorem mesh_lower [Fintype I] [Nonempty I] {a : ℝ} (h : mesh I k < a) :
    period k ≤ (2*Fintype.card I)*a := by
  have pos : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have step : period (k+1) ≤ a*Fintype.card I := (div_le_iff₀ pos).mp h.le
  rw [finer k]
  linarith only [step]

end DistinctPressure.PacketGain.Probe
