import MobiusOverlaps.Partition

/-! Existence and slope bounds for pressure. Logarithms in the
finite pressure averages are natural, so their zero is unchanged
by the paper's base-two normalization. -/

noncomputable section
open Set Real Filter Topology
namespace MobiusOverlaps.Example

theorem log_bounds (w : List Letter) :
    -(w.length*log 25) ≤ log (weight w) ∧ log (weight w) ≤ -(w.length*log 9) := by
  have a := log_le_log (by positivity) (weight_bounds w).1
  have b := log_le_log (weight_pos w) (weight_bounds w).2
  rw [log_pow,one_div,log_inv,mul_neg] at a b
  exact ⟨a,b⟩

theorem power_change {s t : ℝ} (h : s ≤ t) (w : List Letter) :
    (weight w)^s * exp (-(w.length*log 25)*(t-s)) ≤ (weight w)^t ∧
    (weight w)^t ≤ (weight w)^s * exp (-(w.length*log 9)*(t-s)) := by
  have p := weight_pos w
  have d := sub_nonneg.mpr h
  constructor
  · rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_rpow p,log_exp]
    linarith only [mul_le_mul_of_nonneg_right (log_bounds w).1 d]
  · rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_rpow p,log_exp]
    linarith only [mul_le_mul_of_nonneg_right (log_bounds w).2 d]

theorem partition_change {s t : ℝ} (h : s ≤ t) (n : ℕ) :
    partition n s * exp (-(n*log 25)*(t-s)) ≤ partition n t ∧
    partition n t ≤ partition n s * exp (-(n*log 9)*(t-s)) := by
  have e (u : Bits n) := power_change h (representative u)
  simp only [representative,encode_length] at e
  unfold partition
  rw [Finset.sum_mul,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum (fun u _ => (e u).1),Finset.sum_le_sum (fun u _ => (e u).2)⟩

def atDepth (s : ℝ) (n : ℕ) := log (partition n s) / n

theorem slope {s t : ℝ} (h : s ≤ t) {n : ℕ} (hn : 0 < n) :
    atDepth s n - log 25*(t-s) ≤ atDepth t n ∧
    atDepth t n ≤ atDepth s n - log 9*(t-s) := by
  have p := partition_pos n s
  have pn : 0 < (n : ℝ) := by positivity
  have a := log_le_log (by positivity) (partition_change h n).1
  have b := log_le_log (partition_pos n t) (partition_change h n).2
  rw [log_mul p.ne' (exp_pos _).ne',log_exp] at a b
  unfold atDepth
  constructor
  · rw [le_div_iff₀ pn,sub_mul,div_mul_cancel₀ _ pn.ne']
    linarith
  · rw [div_le_iff₀ pn,sub_mul,div_mul_cancel₀ _ pn.ne']
    linarith

theorem at_zero {n : ℕ} (hn : 0 < n) : atDepth 0 n = log 2 := by
  have p : 0 < (n : ℝ) := by positivity
  simp only [atDepth,partition,rpow_zero,Finset.sum_const,Finset.card_univ,
    bits_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one,log_pow]
  exact mul_div_cancel_left₀ _ p.ne'

def pressure (s : ℝ) := limUnder atTop (atDepth s)

theorem pressure_limit {s : ℝ} (hs : 0 ≤ s) : Tendsto (atDepth s) atTop (𝓝 (pressure s)) := by
  have lower : BddBelow (range (atDepth s)) := by
    refine ⟨min 0 (log 2-log 25*s),?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with hz|hp
    · simp [hz,atDepth]
    have a := (slope hs hp).1
    rw [at_zero hp,sub_zero] at a
    exact (min_le_right _ _).trans a
  have h : Tendsto (atDepth s) atTop (𝓝 (pressure_subadditive hs).lim) :=
    (pressure_subadditive hs).tendsto_lim lower
  rwa [pressure,h.limUnder_eq]

theorem pressure_zero : pressure 0 = log 2 := by
  apply tendsto_nhds_unique (pressure_limit le_rfl)
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (at_zero h).symm)

theorem pressure_slope {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    pressure s - log 25*(t-s) ≤ pressure t ∧
    pressure t ≤ pressure s - log 9*(t-s) := by
  have a := pressure_limit hs
  have b := pressure_limit (hs.trans h)
  exact ⟨le_of_tendsto_of_tendsto (a.sub_const _) b
      ((eventually_gt_atTop 0).mono fun _ hn => (slope h hn).1),
    le_of_tendsto_of_tendsto b (a.sub_const _)
      ((eventually_gt_atTop 0).mono fun _ hn => (slope h hn).2)⟩

theorem full_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => log (fullPartition n s)/n) atTop (𝓝 (log 2+pressure s)) := by
  apply (tendsto_const_nhds.add (pressure_limit hs)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [atDepth]
  rw [full_partition,log_mul (by positivity) (partition_pos _ _).ne',log_pow,
    add_div,mul_div_cancel_left₀ _ (by positivity)]

end MobiusOverlaps.Example
