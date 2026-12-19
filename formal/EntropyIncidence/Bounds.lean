import EntropyIncidence.Matrix

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- An absent real parameter denotes order infinity. -/
def entropy (order : Option ℝ) (p : ι → ℝ) : ℝ :=
  match order with
  | none => -log (peak p)
  | some q => renyi q p

def Allowed (order : Option ℝ) : Prop := ∀ q, order = some q → 0 ≤ q

variable {p : ι → ℝ} {m a q : ℝ} {o : Option ℝ}

theorem Law.floor (hp : Law p) (hl : ∀ i, p i ≤ a) (q : ℝ) :
    -log a ≤ renyi q p := by
  apply (encode_strict q).le_iff_le.mp
  rw [hp.encode_renyi]
  have he : (∑ i, p i * encode q (-log a)) = encode q (-log a) := by
    rw [← Finset.sum_mul, hp.sum, one_mul]
  rw [← he]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases eq_or_lt_of_le (hp.nonneg i) with h|h
  · rw [← h, zero_mul, charge_zero]
  exact mul_le_mul_of_nonneg_left
    ((encode_strict q).monotone (neg_le_neg (log_le_log h (hl i)))) h.le

theorem Law.entropy_floor (hp : Law p) (hl : ∀ i, p i ≤ a) (o : Option ℝ) :
    -log a ≤ entropy o p := by
  cases o with
  | some q => exact hp.floor hl q
  | none =>
    obtain ⟨i, hi⟩ := hp.attain
    exact neg_le_neg (log_le_log hp.peak_pos (hi.le.trans (hl i)))

theorem Law.nonnegative (hp : Law p) (o : Option ℝ) : 0 ≤ entropy o p := by
  have h (i : ι) : p i ≤ 1 :=
    (Finset.single_le_sum (f := p) (fun j _ => hp.nonneg j) (Finset.mem_univ i)).trans hp.sum.le
  simpa only [log_one, neg_zero] using hp.entropy_floor h o

theorem Law.renyi_le (hp : Law p) (hm : 0 < m)
    (hn : ((active p).card : ℝ) ≤ m) (hq : 0 ≤ q) : renyi q p ≤ log m := by
  apply (encode_strict q).le_iff_le.mp
  rw [hp.encode_renyi]
  simpa only [hp.sum, log_one, neg_zero, zero_add, one_mul] using
    split_upper hp.nonneg hq hm hn

theorem Law.support_bound (hp : Law p) (hm : 0 < m)
    (hn : ((active p).card : ℝ) ≤ m) (ho : Allowed o) : entropy o p ≤ log m := by
  cases o with
  | some q => exact hp.renyi_le hm hn (ho q rfl)
  | none => exact (hp.floor (le_peak p) 0).trans (hp.renyi_le hm hn le_rfl)

theorem incidence {w : ι → κ → ℝ} (h : Joint w) (hm : 0 < m)
    (hn : ∀ i, ((active (w i)).card : ℝ) ≤ m) (ho : Allowed o) :
    entropy o (cols w) - entropy o (rows w) ≤ log m := by
  cases o with
  | some q => exact sub_le_iff_le_add'.mpr (h.incidence_finite hm hn (ho q rfl))
  | none =>
    have hh := log_le_log h.rowLaw.peak_pos (h.peak_bound hn)
    rw [log_mul hm.ne' h.colLaw.peak_pos.ne'] at hh
    simp only [entropy]
    linarith

end EntropyIncidence
