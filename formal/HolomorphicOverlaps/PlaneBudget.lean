import HolomorphicOverlaps.PlaneObservation

/-!
# A local budget that pays for both the prefix and the added word

The observed gap is used twice. Its square root absorbs the exponential
derivative loss of the original word. The other square root is still
superexponentially small in the logarithmic depth of the added word.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

structure Marked (J : Set ℂ) (W : ℂ → ℂ) (r σ d a : ℝ) (N m : ℕ) : Prop where
  length : N ≤ 2 ^ m
  small : ∀ x ∈ J, ‖W x‖ ≤ σ ^ N * a ^ (m * m)
  zeros : ∃ Z : Finset ℂ, Z.card < 2 ^ m ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ z : ℂ, ‖z‖ ≤ 2 * r → (∀ y ∈ Z, ε ≤ dist z y) →
      W z ≠ 0 ∧ ‖deriv W z‖ ≤ ((2 : ℝ)^m / ε) * ‖W z‖

variable {J : Set ℂ} {W : ℂ → ℂ} {r σ d a s : ℝ} {c N : ℕ} {x : ℂ}

lemma budget_split (hs : 0 < s) (ha : 0 < a) (ha' : a < 1)
    (he : a ^ (2 * (2 * c)) = 1 / 2) (hσ : 0 < σ) (hm : 2 ≤ height s)
    (hn : 64 ≤ c * height s) (hfast : s ≤ (σ ^ 2) ^ N) :
    s ≤ σ ^ N * a ^ (depth (c * height s) * depth (c * height s)) := by
  have hb : 0 ≤ a^2 := sq_nonneg _
  have hb' : a^2 ≤ 1 := pow_le_one₀ ha.le ha'.le
  have he' : (a^2)^(2*c) = 1 / 2 := by rw [← pow_mul]; exact he
  have hsize := (height_decay hb hb' he' hs hm).trans
    (pow_le_pow_of_le_one hb hb' (depth_square hn))
  apply (sq_le_sq₀ hs.le (by positivity)).mp
  rw [sq s, mul_pow, ← pow_mul, Nat.mul_comm N 2, pow_mul,
    ← pow_mul a, Nat.mul_comm _ 2, pow_mul]
  exact mul_le_mul hfast hsize hs.le (by positivity)

lemma mark (hd : DiskBound W r) (hx : ‖x‖ ≤ r)
    (hs : 0 < ‖W x‖) (hmax : ∀ y ∈ J, ‖W y‖ ≤ ‖W x‖)
    (hc : 1 + 8 * d / r ≤ c) (hc' : 0 < c)
    (ha : 0 < a) (ha' : a < 1) (he : a ^ (2 * (2 * c)) = 1 / 2)
    (hσ : 0 < σ) (hm : 64 ≤ height ‖W x‖)
    (hfast : ‖W x‖ ≤ (σ ^ 2) ^ N) (hh : ‖W x‖ ≤ (1 / 2 : ℝ) ^ N) :
    Marked J W r σ d a N (depth (c * height ‖W x‖)) := by
  let n := height ‖W x‖
  have hn : 64 ≤ c * n := hm.trans (Nat.le_mul_of_pos_left _ hc')
  have hgt : c * n < 2 ^ depth (c * n) := Nat.lt_pow_succ_log_self (by decide) _
  have hN : N ≤ n := by
    by_contra! h
    exact hh.not_gt ((pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num) h.le).trans_lt (height_lower hs))
  refine ⟨hN.trans ((Nat.le_mul_of_pos_left _ hc').trans hgt.le), ?_, ?_⟩
  · exact fun y hy => (hmax _ hy).trans (budget_split hs ha ha' he hσ (by omega) hn hfast)
  obtain ⟨Z, hz, hl⟩ := hd.zeroList hx (show 0 < height ‖W x‖ by omega) (height_lower hs)
  refine ⟨Z, (hz.trans (Nat.le_mul_of_pos_left _ hc')).trans_lt hgt, ?_⟩
  intro ε hε hed z hzs hv
  obtain ⟨hh', hu⟩ := hl ε hε z hzs hv
  have hn' : ((c * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ depth (c * n) := by exact_mod_cast hgt.le
  have hcoeff := (budget_coefficient (m := n) hd.radius hc hε hed).trans
    (div_le_div_of_nonneg_right hn' hε.le)
  exact ⟨hh', hu.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))⟩

end HolomorphicOverlaps
