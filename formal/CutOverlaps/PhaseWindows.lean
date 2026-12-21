import CutOverlaps.ClusterScale

/-! A deterministic phase for sparse grid levels. A candidate
window has width twice the safety radius. Its enlarged boundary
strip still misses the corresponding strips of all other windows,
including strips on the opposite side of a grid period. -/

noncomputable section
namespace CutOverlaps.Phase
open Components

def period (k : ℕ) := tolerance k

def radius (k : ℕ) := period k / (8 * (k:ℝ))

def candidate {k : ℕ} (a : ℝ) (i : Fin k) :=
  a + 8 * (i.val:ℝ) * radius k

def near (k : ℕ) (t θ r : ℝ) : Prop :=
  ∃ z : ℤ, |t + θ - (z:ℝ) * period k| ≤ r

theorem period_pos (k : ℕ) : 0 < period k := tolerance_pos _

theorem radius_pos {k : ℕ} (hk : 0 < k) : 0 < radius k :=
  div_pos (period_pos k) (by positivity)

theorem period_eq {k : ℕ} (hk : 0 < k) : period k = 8*(k:ℝ)*radius k := by
  rw [radius,mul_div_cancel₀ _ (by positivity)]

theorem fourfold {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ (2:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem next_small {k : ℕ} (hk : 4 ≤ k) : period (2*k) ≤ 2*radius k := by
  have p := period_pos k
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have b : 4*(k:ℝ) ≤ 2^k := by exact_mod_cast fourfold hk
  have e : period k = 1/(2:ℝ)^k := by
    rw [period,tolerance_nat,one_div,one_div,inv_pow]
  have h : period (2*k) = period k * period k := by
    rw [period,period,tolerance_nat,tolerance_nat,two_mul,pow_add]
  rw [h,radius,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 8*k)).mpr
  have a : period k * (4*k) ≤ 1 := by
    rw [e,div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr (by rwa [one_mul])
  linarith only [mul_le_mul_of_nonneg_left a p.le]

theorem candidate_bounds {k : ℕ} (hk : 4 ≤ k) (a : ℝ) (i : Fin k) :
    a ≤ candidate a i ∧ candidate a i + period (2*k) ≤ a + period k := by
  have p := radius_pos (show 0 < k by omega)
  have up : (i.val:ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  unfold candidate
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  rw [period_eq (show 0 < k by omega)]
  linarith only [mul_le_mul_of_nonneg_right up p.le,p,next_small hk]

theorem enclosed {k : ℕ} {a θ t : ℝ} {i : Fin k}
    (lo : candidate a i ≤ θ) (hi : θ ≤ candidate a i + 2*radius k)
    (edge : near k t θ (radius k)) :
    near k t (candidate a i) (3*radius k) := by
  obtain ⟨z,hz⟩ := edge
  obtain ⟨l,u⟩ := abs_le.mp hz
  exact ⟨z,abs_le.mpr ⟨by linarith only [l,hi],by linarith only [u,lo,hi]⟩⟩

end CutOverlaps.Phase
