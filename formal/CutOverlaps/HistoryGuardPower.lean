import CutOverlaps.PacketGainLongSat

/-! Polynomial amounts of lost precision are absorbed before the
(2+ζ)x test. We keep the factor P^n explicitly in the chosen threshold. -/

noncomputable section
open Set Filter Topology DistinctPressure DistinctPressure.PacketGain
namespace CutOverlaps.History.Trial
open Components Phase

namespace GuardPower

theorem absorbed {ζ : ℝ} (hz : 0 < ζ) (l : ℕ) :
    ∀ᶠ x : ℝ in atTop, x^l ≤ Scale.resolution (ζ*x) := by
  have pos := mul_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hz
  have pay := (isLittleO_pow_exp_pos_mul_atTop l pos).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_gt_atTop 0,pay] with x hx fee
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.le _),one_mul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_assoc] at fee
  rw [Scale.resolution,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  exact fee

theorem scales {ζ : ℝ} (hz : 0 < ζ) (A B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      let k := ⌈x^2⌉₊
      let r := n*k
      1 ≤ r ∧ n ≤ r ∧ k ≤ r ∧ 1 ≤ Scale.resolution (2*x) ∧
      A*(r:ℝ) ≤ Scale.resolution x ∧ B*(r:ℝ)^3 ≤ Scale.resolution (ζ*x) := by
  obtain ⟨a,fast⟩ := eventually_atTop.1 (absorbed zero_lt_one 5)
  obtain ⟨b,faster⟩ := eventually_atTop.1 (absorbed hz 13)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop A,eventually_ge_atTop B,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with n big ca cb ha hb
  intro x hx k r
  have pos := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega : 0 < n)) hx
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have first : n ≤ r := Nat.le_mul_of_pos_right _ hk
  have bound : (r:ℝ) ≤ x^4 := (LongRow.rows_bound big hx).2
  refine ⟨le_trans (by omega) first,first,Nat.le_mul_of_pos_left _ (by omega),?_,?_,?_⟩
  · exact Real.one_le_rpow (by norm_num) (by positivity)
  · calc
      _ ≤ x*x^4 := mul_le_mul ((Nat.cast_le.mpr ca).trans hx) bound (Nat.cast_nonneg _) pos.le
      _ = x^5 := by ring
      _ ≤ _ := by simpa only [one_mul] using fast x (ha.trans hx)
  · calc
      _ ≤ x*(x^4)^3 := by gcongr; exact (Nat.cast_le.mpr cb).trans hx
      _ = x^13 := by ring
      _ ≤ _ := faster x (hb.trans hx)

def index (p n : ℕ) (y : ℝ) := ⌈y⌉₊ + p*n + 1

theorem fine {p n : ℕ} {P y : ℝ} (hp : 1 ≤ P) (old : P ≤ p) :
    2*period (index p n y) ≤ (P^n)⁻¹ * tolerance y := by
  have pos := zero_lt_one.trans_le hp
  apply (le_inv_mul_iff₀ (pow_pos pos n)).mpr
  have cap : P ≤ (2:ℝ)^p := old.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le cap n)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (period_pos (index p n y)).le)
  refine le.trans ?_
  rw [←pow_mul,←mul_assoc,←pow_succ,period,tolerance_cost,index,Nat.cast_add,
    Nat.cast_add,Nat.cast_add]
  exact tolerance_anti (by linarith only [Nat.le_ceil y])

theorem coarse {k v : ℕ} {y : ℝ} (fee : (k:ℝ) + v ≤ y) :
    k*tolerance y ≤ period v := by
  have le : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self.le
  refine (mul_le_mul_of_nonneg_right le (tolerance_pos _).le).trans ?_
  rw [tolerance_cost]
  exact tolerance_anti (by linarith only [fee])

end GuardPower

end CutOverlaps.History.Trial
