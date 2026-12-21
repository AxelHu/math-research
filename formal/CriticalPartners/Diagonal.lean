import CriticalPartners.Limits

/-! The finite-scale diagonal. Here Q p n is the actual good-set statement
at the fixed precision p and the input length n. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

theorem increasing_stages {Q : ℕ → ℕ → Prop}
    (hQ : ∀ p : ℕ, 0 < p → ∀ᶠ n in atTop, Q p n) :
    ∃ P : ℕ → ℕ, Monotone P ∧ Tendsto P atTop atTop ∧ (∀ i, 0 < P i) ∧
      ∀ᶠ i in atTop, Q (P i) i := by
  classical
  let ready (n p : ℕ) := 0 < p ∧ ∀ m ≥ n, Q p m
  let stage (n : ℕ) := Nat.findGreatest (ready n) n
  let P (n : ℕ) := max 1 (stage n)
  have hmono : Monotone stage := by
    intro i j hij
    exact Nat.findGreatest_mono
      (fun _ hp => ⟨hp.1, fun _ hm => hp.2 _ (hij.trans hm)⟩) hij
  refine ⟨P, fun _ _ hij => max_le_max le_rfl (hmono hij), ?_,
    fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  · apply tendsto_atTop.2
    intro b
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hQ (b+1) (Nat.succ_pos _))
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (b+1)] with n hn hb
    have hr : ready n (b+1) := ⟨Nat.succ_pos _, fun m hm => ha m (hn.trans hm)⟩
    exact ((Nat.le_succ b).trans (Nat.le_findGreatest hb hr)).trans (le_max_right ..)
  · obtain ⟨a, ha⟩ := eventually_atTop.mp (hQ 1 Nat.zero_lt_one)
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 1] with n hn hb
    have hr : ready n 1 := ⟨Nat.zero_lt_one, fun m hm => ha m (hn.trans hm)⟩
    have hs : ready n (stage n) := Nat.findGreatest_spec hb hr
    unfold P
    rw [max_eq_right (show 1 ≤ stage n from hs.1)]
    exact hs.2 n le_rfl

/-- The cost function can be chosen simultaneously with all fixed-precision
assertions. A single precision is used per input length. -/
theorem budget_diagonal {Q : ℕ → ℕ → Prop} {h : ℕ → ℝ} (hh : ∀ n, 0 ≤ h n)
    (hQ : ∀ p : ℕ, 0 < p → ∀ᶠ n : ℕ in atTop,
      Q p n ∧ h n + (log n / log 2) ^ 2 ≤ (n : ℝ) / p) :
    ∃ (g : ℕ → ℝ) (P : ℕ → ℕ), SourceBudget g ∧ Tendsto P atTop atTop ∧
      (∀ n, g n = 3 * n / P n) ∧
      ∀ᶠ n in atTop, Q (P n) n ∧ h n + (log n / log 2) ^ 2 ≤ g n := by
  obtain ⟨P, hmon, htend, hp, hgood⟩ := increasing_stages hQ
  let g (n : ℕ) := 3 * (n : ℝ) / P n
  have hg : ∀ᶠ n in atTop, Q (P n) n ∧ h n + (log n / log 2) ^ 2 ≤ g n := by
    filter_upwards [hgood] with n hn
    exact ⟨hn.1, hn.2.trans (div_le_div_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.cast_nonneg _))⟩
  have hr (n : ℕ) (hn : 0 < n) : g n / n = 3 / P n := by
    have hpn := hp n
    unfold g
    field_simp
  refine ⟨g, P, ⟨?_, ?_, ?_, ?_⟩, htend, fun _ => rfl, hg⟩
  · intro n hn
    have hpn := hp n
    unfold g
    positivity
  · intro i j hi hij
    rw [hr i hi, hr j (hi.trans_le hij)]
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp i)
      (by exact_mod_cast hmon hij)
  · have ht : Tendsto (fun n => (P n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp htend
    apply (ht.const_div_atTop 3).congr'
    exact (eventually_gt_atTop 0).mono (fun n hn => (hr n hn).symm)
  · exact hg.mono (fun n hn => (le_add_of_nonneg_left (hh n)).trans hn.2)

/-- An exponent deficit of p⁻² can be absorbed on a finite window b ≤ p n. -/
theorem finite_exponent {s p n b : ℝ} (hp : 1 ≤ p) (hn : 0 ≤ n) (hb : b ≤ p * n) :
    n / p ^ 2 - (s - 1 / p ^ 2) * b ≤ 3 * n / p - s * b := by
  have hp' : 0 < p := by linarith
  field_simp
  nlinarith

end CriticalPartners
