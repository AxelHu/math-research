import EntropyTangents.Visits
import EntropyTangents.Fiber

/-! Conditional cost of a short list of branch labels. The soft bound
has an arbitrary parameter s so it applies to lists that can be wrong
on a small exceptional set. -/

noncomputable section

namespace EntropyTangents

open Finset

theorem log_support {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    x * Real.log z + x - z ≤ x * Real.log x := by
  rcases hx.eq_or_lt with he | he
  · subst x
    simpa using hz.le
  have h := Real.log_le_sub_one_of_pos (div_pos hz he)
  rw [Real.log_div hz.ne' he.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h he.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ he.ne'] at hh
  linarith

theorem variational {ι : Type*} (s : Finset ι) (π z : ι → ℝ)
    (hπ : ∀ i ∈ s, 0 ≤ π i) (hz : ∀ i ∈ s, 0 < z i)
    (hn : ∑ i ∈ s, π i = 1) :
    (∑ i ∈ s, π i * Real.log (z i)) + 1 - (∑ i ∈ s, z i)
      ≤ ∑ i ∈ s, π i * Real.log (π i) := by
  have hh := sum_le_sum fun i hi => log_support (hπ i hi) (hz i hi)
  rw [sum_sub_distrib, sum_add_distrib, hn] at hh
  exact hh

/-- Here k is the total number of branches, m is the permitted list
size and e is the probability of falling outside the list. -/
theorem soft_list (k m : ℕ) (L : Finset ℕ) (π : ℕ → ℝ) {s e : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hs : 0 < s)
    (hL : L ⊆ range k) (hcap : L.card ≤ m)
    (hπ : ∀ i ∈ range k, 0 ≤ π i) (hn : ∑ i ∈ range k, π i = 1)
    (he : ∑ i ∈ range k \ L, π i = e) :
    Real.log k - Real.log m - s - e * (Real.log k - Real.log m - Real.log s)
      ≤ Real.log k + ∑ i ∈ range k, π i * Real.log (π i) := by
  classical
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let z (i : ℕ) := if i ∈ L then (m:ℝ)⁻¹ else s / k
  have hz : ∀ i ∈ range k, 0 < z i := by
    intro i _
    unfold z
    split_ifs <;> positivity
  have hmass : ∑ i ∈ L, π i = 1-e := by
    have h := sum_sdiff hL (f := π)
    rw [hn, he] at h
    linarith
  have test : (∑ i ∈ range k, π i * Real.log (z i)) =
      e * (Real.log s - Real.log k) + (1-e) * (-Real.log m) := by
    rw [← sum_sdiff hL, ← hmass, ← he]
    rw [sum_mul, sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun i hi => ?_
      rw [show z i = s/k from if_neg (mem_sdiff.mp hi).2,
        Real.log_div hs.ne' hk'.ne']
    · refine sum_congr rfl fun i hi => ?_
      rw [show z i = (m:ℝ)⁻¹ from if_pos hi, Real.log_inv]
  have budget : ∑ i ∈ range k, z i ≤ s + 1 := by
    rw [← sum_sdiff hL]
    refine add_le_add ?_ ?_
    · calc
        _ = ∑ _i ∈ range k \ L, s / k := sum_congr rfl fun i hi =>
          if_neg (mem_sdiff.mp hi).2
        _ = ((range k \ L).card:ℝ) * (s / k) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (k:ℝ) * (s / k) := by
          apply mul_le_mul_of_nonneg_right _ (div_pos hs hk').le
          exact_mod_cast (card_le_card sdiff_subset).trans (card_range k).le
        _ = s := mul_div_cancel₀ _ hk'.ne'
    · calc
        _ = ∑ _i ∈ L, (m:ℝ)⁻¹ := sum_congr rfl fun i hi => if_pos hi
        _ = (L.card:ℝ) * (m:ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (m:ℝ) * (m:ℝ)⁻¹ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcap) (inv_pos.mpr hm').le
        _ = 1 := mul_inv_cancel₀ hm'.ne'
  have h := variational (range k) π z hπ hz hn
  rw [test] at h
  linarith

/-- Combining the two label prices at the endpoint. Equality in the
first-moment budget forces total mass one if the coprime part exceeds one. -/
theorem endpoint_mass {p₀ p₁ : ℕ} (hp₀ : 1 < p₀) (hp₁ : 0 < p₁)
    {mass : ℝ} (hmin : 1 ≤ mass)
    (h : mass * Real.log p₀ + Real.log p₁ ≤ Real.log ((p₀:ℝ) * p₁)) :
    mass = 1 := by
  have hp : 1 < (p₀:ℝ) := by exact_mod_cast hp₀
  have hq : 0 < (p₁:ℝ) := by exact_mod_cast hp₁
  rw [Real.log_mul (by linarith) hq.ne'] at h
  apply le_antisymm _ hmin
  exact (mul_le_mul_iff_left₀ (Real.log_pos hp)).mp (by linarith)

end EntropyTangents
