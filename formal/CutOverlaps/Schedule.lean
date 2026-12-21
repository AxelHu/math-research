import CutOverlaps.Remote
import CutOverlaps.Limit

/-! Explicit numerical cost of the tree estimates along the
dyadic schedule, including the normalization by the target count. -/

noncomputable section
open Filter Topology
namespace CutOverlaps

def treeBound (C : ℝ) (e : ℕ → ℝ) (c n i : ℕ) :=
  C * (1 + (width c n i:ℝ) * dropAt e c n i)

def remoteBound (C : ℝ) (e : ℕ → ℝ) (c n : ℕ) :=
  2 * (1+C) + C * (c:ℝ) * n * (4 * e ((2:ℕ)^(c*n) / 8))

theorem treeBound_nonneg {C : ℝ} (hC : 0 ≤ C) {e : ℕ → ℝ} (he : Antitone e)
    (c n i : ℕ) : 0 ≤ treeBound C e c n i := by
  have h : 0 ≤ dropAt e c n i := sub_nonneg.mpr (he (ordered_grids c n i))
  unfold treeBound
  positivity

theorem price_split (C : ℝ) (e : ℕ → ℝ) (c n i : ℕ) :
    (1 + treeBound C e c n i) / ((2^i:ℕ):ℝ) =
      (1+C) * (1/2:ℝ)^i + C * (c:ℝ) * n * dropAt e c n i := by
  rw [one_div,inv_pow]
  unfold treeBound width
  push_cast
  field_simp
  ring

theorem sum_price {C : ℝ} (hC : 0 ≤ C) {e : ℕ → ℝ} (he : Antitone e)
    (z : ∀ j, 0 ≤ e j) {c n : ℕ} (hc : 0 < c) (hn : 0 < n)
    {t : Finset ℕ} {price : ℕ → ℝ} (cap : ∀ i ∈ t, price i ≤ treeBound C e c n i) :
    (∑ i ∈ t, (1 + price i) / ((2^i:ℕ):ℝ)) ≤ remoteBound C e c n := by
  have a : ∑ i ∈ t, (1/2:ℝ)^i ≤ 2 := by
    have b : (0:ℝ) ≤ 1/2 := by norm_num
    have d : (1/2:ℝ) < 1 := by norm_num
    refine ((summable_geometric_of_lt_one b d).sum_le_tsum t
      (fun _ _ => by positivity)).trans_eq ?_
    rw [tsum_geometric_of_lt_one b d]
    norm_num
  calc
    _ ≤ ∑ i ∈ t, (1 + treeBound C e c n i) / ((2^i:ℕ):ℝ) :=
      Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right
        (add_le_add le_rfl (cap i hi)) (by positivity)
    _ ≤ _ := by
      simp only [price_split,Finset.sum_add_distrib,←Finset.mul_sum,remoteBound]
      rw [mul_comm 2 (1+C)]
      exact add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
        (mul_le_mul_of_nonneg_left (total_drop hc hn he z t) (by positivity))

theorem schedule_length {n c s : ℕ} (hs : n ≤ s) (hs' : s ≤ c*n) (i : ℕ) :
    spanLength n s (2^i) ≤ width c n i := by
  unfold spanLength width
  have p : 0 < (2:ℕ)^i := by positivity
  calc
    _ ≤ s + (2^i-1)*s := Nat.add_le_add_right hs _
    _ = 2^i * s := by
      rw [add_comm,←Nat.succ_mul]
      exact congrArg (fun k : ℕ => k*s) (show Nat.succ (2^i-1) = 2^i by omega)
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hs'

theorem low_diverges {c : ℕ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (2:ℕ)^(c*n) / 8) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (b*8)] with n h
  refine (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr ?_
  have u : n ≤ c*n := le_mul_of_one_le_left (Nat.zero_le _) hc
  exact (h.trans u).trans (Nat.lt_two_pow_self).le

theorem remote_limit {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (C : ℝ) {c : ℕ} (hc : 0 < c) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hn : Tendsto n l atTop) :
    Tendsto (fun i => remoteBound C e c (n i) / (n i:ℝ)) l (𝓝 0) := by
  have a : Tendsto (fun i => ((n i:ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have b := he.comp ((low_diverges hc).comp hn)
  have z := ((tendsto_const_nhds (x := 2*(1+C))).mul a).add
    ((tendsto_const_nhds (x := C*c)).mul ((tendsto_const_nhds (x := (4:ℝ))).mul b))
  simp only [mul_zero,add_zero,Function.comp_apply] at z
  refine z.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have p : (n i:ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by omega)
  unfold remoteBound
  field_simp

end CutOverlaps
