import EntropyIncidence.Window
import EntropyIncidence.Groups

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {p : ι → ℝ} {v : κ → ℝ} {w : κ → ℝ}
variable {a H M q Q : ℝ}

theorem moving_interval (hp : Law p) (hv : Law v)
    (hH : 0 < H) (hsize : ((active p).card : ℝ) ≤ H)
    (ha : 0 < a) (hM : 1 ≤ M)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = a) (hl : ∀ j, w j ≤ v j)
    (hu : ∀ j, w j ≤ a/M) (hq : 0 ≤ q) (hqQ : q ≤ Q) :
    a * log M/(1+max (Q-1) 0 * log M) - log H ≤ renyi q v - renyi q p := by
  have hpos := zero_lt_one.trans_le hM
  have hb : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have ht := hv.window ha (inv_pos.mpr hpos) hb hw hs hl
    (fun j => by rw [← div_eq_mul_inv]; exact hu j) hqQ
  rw [log_inv, neg_neg] at ht
  exact sub_le_sub ht (hp.renyi_le hH hsize hq)

/-- This form includes order one and has a uniform constant as the endpoint tends to one. -/
theorem moving_half (hp : Law p) (hv : Law v)
    (hH : 0 < H) (hsize : ((active p).card : ℝ) ≤ H)
    (ha : 0 < a) (hM : 1 ≤ M)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = a) (hl : ∀ j, w j ≤ v j)
    (hu : ∀ j, w j ≤ a/M) (hq : 0 ≤ q) (hqQ : q ≤ Q) (hc : (Q-1)*log M ≤ 1) :
    a * log M/2 - log H ≤ renyi q v - renyi q p := by
  have hm := log_nonneg hM
  have hb : max (Q-1) 0 * log M ≤ 1 := by
    rcases le_total (Q-1) 0 with h | h
    · rw [max_eq_right h, zero_mul]
      exact zero_le_one
    rwa [max_eq_left h]
  apply le_trans _ (moving_interval hp hv hH hsize ha hM hw hs hl hu hq hqQ)
  refine sub_le_sub ?_ le_rfl
  apply div_le_div_of_nonneg_left (mul_nonneg ha.le hm) _ (by linarith)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_max_right _ _) hm)

theorem incidence_atom (hp : Law p) (hv : Law v) {j : κ}
    (ha : 0 < a) (he : a ≤ v j) (hq : 1 < q) :
    renyi q v - renyi q p ≤ (1 + 1 / (q-1)) * (-log a) := by
  have hn : 0 ≤ renyi q p := hp.nonnegative (some q)
  exact (sub_le_self _ hn).trans (hv.atom_bound ha he hq)

theorem incidence_infinity (hp : Law p) {j : κ} (ha : 0 < a) (he : a ≤ v j) :
    entropy none v - entropy none p ≤ -log a :=
  (sub_le_self _ (hp.nonnegative none)).trans (atom_infinity ha he)

end EntropyIncidence
