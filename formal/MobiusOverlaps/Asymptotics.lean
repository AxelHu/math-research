import MobiusOverlaps.Cost

/-! The polynomial overhead disappears after division by the word
length. The transfer statements also cover general subexponential
bounds on the multiplicity of a restriction. -/

noncomputable section
open Real Filter Topology
namespace MobiusOverlaps.Small

def Subexp (N : ℕ → ℕ) := Tendsto (fun n : ℕ => log (N n) / n) atTop (𝓝 0)

theorem subexp_constant (m : ℕ) : Subexp (fun _ => m) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem subexp_budget (m : ℕ) : Subexp (budget m) := by
  have hlog : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => (log 2 + m * log 3) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := hc.add (hlog.const_mul (m:ℝ))
  rw [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with n
    have hn : (1:ℝ) ≤ budget m n := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by unfold budget; positivity)
    exact div_nonneg (log_nonneg hn) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q : 0 < (n:ℝ) := by positivity
  have a := log_le_log (by positivity : (0:ℝ) < 2*n+1)
    (by linarith : 2*(n:ℝ)+1 ≤ 3*n)
  rw [log_mul (by norm_num) q.ne'] at a
  dsimp only [budget]
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow,←mul_div_assoc,←add_div,
    div_le_div_iff_of_pos_right q]
  nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) m)]

theorem same_rate {N : ℕ → ℕ} (hN : Subexp N) {A B : ℕ → ℝ} {c : ℝ}
    (gap : ∀ n, A n ≤ B n ∧ B n ≤ A n + c * log (N n)) {s : ℝ} :
    Tendsto (fun n : ℕ => A n / n) atTop (𝓝 s) ↔
    Tendsto (fun n : ℕ => B n / n) atTop (𝓝 s) := by
  unfold Subexp at hN
  have h := hN.const_mul c
  rw [mul_zero] at h
  constructor
  · intro ha
    have u := ha.add h
    rw [add_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha u (fun n =>
      div_le_div_of_nonneg_right (gap n).1 (by positivity)) ?_
    intro n
    dsimp only
    rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (gap n).2 (by positivity)
  · intro hb
    have l := hb.sub h
    rw [sub_zero] at l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l hb ?_ (fun n =>
      div_le_div_of_nonneg_right (gap n).1 (by positivity))
    intro n
    dsimp only
    rw [←mul_div_assoc,←sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (gap n).2) (by positivity)

end MobiusOverlaps.Small
