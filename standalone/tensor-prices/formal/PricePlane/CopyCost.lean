module

public import PricePlane.Copy
public import PricePlane.Cost

/-!
# The asymptotic cost of a three-station copy

The price ledger uses the two EPRs before filtering, the projection
factor and the independent three-party tag left behind. The argument
only needs a nonnegative total perimeter plus scale parameter.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Sparse

open Real Filter Topology

variable {Q q k : ℕ}

def charge (D : Sparse Q) (ab ac bc lam : ℝ) :=
  (ac+bc) * log (4*(Q : ℝ)) - (ab+ac+bc)/2 * log D.size +
    lam * log ((4*(Q : ℝ))/√(D.size : ℝ))

theorem charge_eq (hq : 0 < q) (D : Sparse (q^k)) (hd : 0 < D.size) (ab ac bc lam : ℝ) :
    D.charge ab ac bc lam = k * ((ac+bc-ab+lam)/2 * log q) +
      (ac+bc+lam)*log 4 + (ab+ac+bc+lam)/2 * deficit q k D.size := by
  rw [charge,log_div (by positivity) (by positivity),
    log_sqrt (by positivity),log_mul (by norm_num) (by positivity),Nat.cast_pow,
    log_pow,deficit]
  ring

theorem finite_charge (hq : 2 ≤ q) (hk : 0 < k) {ab ac bc lam : ℝ}
    (h : 0 ≤ ab+ac+bc+lam) :
    ∃ D : Sparse (q^(k*k)), 0 < D.size ∧
      D.charge ab ac bc lam / ((k : ℝ) * k) ≤ (ac+bc-ab+lam)/2 * log q +
        ((ac+bc+lam)*log 4 / ((k : ℝ)*k) + 2*(ab+ac+bc+lam)*log q / k) := by
  obtain ⟨D,hD⟩ := dense hq hk
  have hp : 0 < q := by omega
  have hd : 0 < D.size := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hD
    exact (pow_pos hp _).not_ge hD
  have he : deficit q (k*k) D.size ≤ ((4:ℝ)*k)*log q := by
    rw [deficit,sub_le_iff_le_add,← log_pow,
      show (4:ℝ)*k = ((4*k : ℕ) : ℝ) by push_cast; rfl,← log_pow,
      ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast hD)
  refine ⟨D,hd,?_⟩
  rw [charge_eq hp D hd,Nat.cast_mul]
  have hn : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity),add_mul _ _ ((k : ℝ)*k),add_mul _ _ ((k : ℝ)*k),
    div_mul_cancel₀ _ (by positivity : (0:ℝ)<k*k).ne',
    ← mul_assoc (_ / (k : ℝ)),div_mul_cancel₀ _ hn.ne']
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (ab+ac+bc+lam)/2))).trans_eq (by ring)

theorem asymptotic_copy (hq : 2 ≤ q) {ab ac bc lam : ℝ} (h : 0 ≤ ab+ac+bc+lam)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ D : Sparse (q^(k*k)), 0 < D.size ∧
      D.charge ab ac bc lam / ((k : ℝ) * k) ≤ (ac+bc-ab+lam)/2 * log q + ε := by
  have hu : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc := ((tendsto_const_nhds (x := (ac+bc+lam)*log 4)).div_atTop
    (hu.atTop_mul_atTop₀ hu)).add
    ((tendsto_const_nhds (x := 2*(ab+ac+bc+lam)*log q)).div_atTop hu)
  rw [zero_add] at hc
  filter_upwards [eventually_gt_atTop 0, hc.eventually_lt_const hε] with k hk he
  obtain ⟨D,hd,h₁⟩ := finite_charge hq hk h
  exact ⟨D,hd,h₁.trans (add_le_add le_rfl he.le)⟩

end PhasePrices.Plane.Sparse
