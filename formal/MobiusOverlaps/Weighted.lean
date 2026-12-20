import MobiusOverlaps.Crossing

/-! Weighted partition sums for the uniform reference law, using
the actual grouped masses. The parameter r may be zero. -/

noncomputable section
open Set Real Filter Topology
namespace MobiusOverlaps.Example

theorem full_mass (n : ℕ) (w : Spelling n) :
    mass (full n) (full n w) = ((4 : ℝ)^n)⁻¹ := by
  have h : multiplicity (full n) (full n w) = 1 :=
    full_fibre n ⟨_,mem_range_self w⟩
  rw [mass,h,spellings_card,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,one_div]

theorem intrinsic_mass (n : ℕ) (u : Bits n) :
    mass (restricted n) (intrinsic n u) = ((2 : ℝ)^n)⁻¹ := by
  have h : multiplicity (restricted n) (intrinsic n u) = 2^n :=
    restricted_fibre n ⟨_,(restricted_range n).symm ▸ mem_range_self u⟩
  rw [mass,h,spellings_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    show (4 : ℝ) = 2*2 by norm_num,mul_pow]
  field_simp

def fullSum (r : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ w : Spelling n, mass (full n) (full n w) ^ r * weight (encode w) ^ ((1-r)*s)

def intrinsicSum (r : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ u : Bits n, mass (restricted n) (intrinsic n u) ^ r *
    weight (representative u) ^ ((1-r)*s)

theorem full_split (r : ℝ) (n : ℕ) (s : ℝ) :
    fullSum r n s = (((4 : ℝ)^n)⁻¹)^r * fullPartition n ((1-r)*s) := by
  simp only [fullSum,full_mass,fullPartition,Finset.mul_sum]

theorem intrinsic_split (r : ℝ) (n : ℕ) (s : ℝ) :
    intrinsicSum r n s = (((2 : ℝ)^n)⁻¹)^r * partition n ((1-r)*s) := by
  simp only [intrinsicSum,intrinsic_mass,partition,Finset.mul_sum]

def average (Z : ℕ → ℝ → ℝ) (s : ℝ) (n : ℕ) := log (Z n s) / n

theorem scaled_average {c : ℝ} (hc : 0 < c) {Z : ℕ → ℝ} (pos : ∀ n, 0 < Z n)
    {b : ℝ} (limit : Tendsto (fun n : ℕ => log (Z n)/n) atTop (𝓝 b)) (r : ℝ) :
    Tendsto (fun n : ℕ => log ((((c^n)⁻¹)^r) * Z n)/n) atTop (𝓝 (b-r*log c)) := by
  apply (limit.sub_const (r*log c)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pn : 0 < (n : ℝ) := by positivity
  rw [log_mul (by positivity) (pos n).ne',log_rpow (by positivity),log_inv,log_pow]
  field_simp
  ring

theorem full_sum_limit {r s : ℝ} (hr : r < 1) (hs : 0 ≤ s) :
    Tendsto (average (fullSum r) s) atTop
      (𝓝 (pressure ((1-r)*s) + (log 2-r*(2*log 2)))) := by
  have hv := mul_nonneg (sub_pos.mpr hr).le hs
  have p (n) : 0 < fullPartition n ((1-r)*s) := by
    rw [full_partition]
    exact mul_pos (by positivity) (partition_pos _ _)
  have h := scaled_average (by norm_num : (0:ℝ) < 4) p (full_limit hv) r
  have four : log 4 = 2*log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  have e : log 2 + pressure ((1-r)*s) - r*log 4 =
      pressure ((1-r)*s) + (log 2-r*(2*log 2)) := by rw [four]; ring
  rw [e] at h
  unfold average
  simpa only [full_split] using h

theorem intrinsic_sum_limit {r s : ℝ} (hr : r < 1) (hs : 0 ≤ s) :
    Tendsto (average (intrinsicSum r) s) atTop
      (𝓝 (pressure ((1-r)*s) + (-(r*log 2)))) := by
  have hv := mul_nonneg (sub_pos.mpr hr).le hs
  have h := scaled_average (by norm_num : (0:ℝ) < 2)
    (fun n => partition_pos n ((1-r)*s)) (pressure_limit hv) r
  unfold average
  simpa only [intrinsic_split,sub_eq_add_neg] using h

end MobiusOverlaps.Example
