import EntropySubgroups.Spectrum.Cover
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A set with small relative boundary

The logarithms of the box sizes have total growth at most O(R^6 L)
over exponentially many steps. Some single step therefore absorbs all
translations in D with small relative loss.
-/

noncomputable section

open Finset Real
open scoped Pointwise

namespace EntropySubgroups.Spectrum

variable {R L : ℝ}

private theorem half_le_log {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    d / 2 ≤ log (1+d) := by
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  have : 0 < 1 + d := by positivity
  field_simp
  nlinarith only [hd, mul_le_mul_of_nonneg_left hd' hd]

private theorem exponential_room (hr : 1 ≤ R) (hl : 1 ≤ L) :
    42 * R^6 * L * (64 * R) < exp (40 * R * L + -2 * L) := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hb : 4 * R * L ≤ exp (4 * R * L) := by linarith [add_one_le_exp (4 * R * L)]
  calc
    _ = 2688 * R^7 * L := by ring
    _ < 65536 * R^7 * L := by gcongr; norm_num
    _ ≤ 65536 * R^8 * L^8 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide))
        (by norm_num)) (le_self_pow₀ hl (by decide)) hL.le (by positivity)
    _ = (4 * R * L)^8 := by ring
    _ ≤ exp (4 * R * L)^8 := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ _ := by
      rw [← exp_nat_mul, exp_le_exp]
      norm_num
      nlinarith only [hL, le_mul_of_one_le_left hL.le hr]

private theorem box_budget (hr : 1 ≤ R) (hl : 1 ≤ L) :
    ∃ m : ℕ, log ((m : ℝ) + 1) ≤ 42 * R * L ∧
      42 * R^6 * L < m * log (1 + exp (-2*L) / (32*R)) := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  let m := ⌈exp (40*R*L)⌉₊
  refine ⟨m, ?_, ?_⟩
  · have hsize : (m : ℝ) < exp (40*R*L) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    have hbase : 1 ≤ exp (40*R*L) := one_le_exp_iff.mpr (by positivity)
    have htwo : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
    apply (log_le_iff_le_exp (by positivity)).mpr
    calc
      _ ≤ exp (40*R*L) * 3 := by linarith
      _ ≤ exp (40*R*L) * exp 2 := mul_le_mul_of_nonneg_left htwo (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]
        linarith only [one_le_mul_of_one_le_of_one_le hr hl]
  · have hd : exp (-2*L) / (32*R) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [exp_le_one_iff.mpr (show -2*L ≤ 0 by linarith)]
    have h := exponential_room hr hl
    rw [exp_add] at h
    calc
      _ < exp (40*R*L) * exp (-2*L) / (64*R) := (lt_div_iff₀ (by positivity)).mpr h
      _ = exp (40*R*L) * (exp (-2*L) / (32*R) / 2) := by ring
      _ ≤ (m : ℝ) * log (1 + exp (-2*L) / (32*R)) :=
        mul_le_mul (Nat.le_ceil _) (half_le_log (by positivity) hd)
          (by positivity) (by positivity)

private theorem slow_step (x : ℕ → ℝ) (m : ℕ) (t : ℝ)
    (h : x m - x 0 < m * t) : ∃ k < m, x (k+1) - x k ≤ t := by
  by_contra! hn
  have hsum := sum_le_sum (s := range m) (fun i hi => (hn i (mem_range.mp hi)).le)
  rw [sum_const, card_range, nsmul_eq_mul, sum_range_sub] at hsum
  exact h.not_ge hsum

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The size and relative boundary bounds hold simultaneously. -/
theorem exists_small_boundary (A : Finset G) (hA : A.Nonempty)
    (hR : ((A - A).card : ℝ) ≤ R * A.card) (hl : 1 ≤ L)
    {X : Finset G} (hx : (X.card : ℝ) ≤ R^5)
    (hc : A - A + (A - A) ⊆ X + (A - A)) :
    ∃ B : Finset G, B.Nonempty ∧
      log B.card ≤ log A.card + 43 * R^6 * L ∧
      ((B + (A - A)).card : ℝ) ≤ (1 + exp (-2*L) / (32*R)) * B.card := by
  have hr := one_le_doubling hA hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hD : (A - A).Nonempty := ⟨0, hA.zero_mem_sub⟩
  have hDp : (0 : ℝ) < (A - A).card := by exact_mod_cast hD.card_pos
  obtain ⟨m, hm, hbudget⟩ := box_budget hr hl
  obtain ⟨B, hB⟩ := exists_boxes hc
  have hne (k) : (B k).Nonempty := hD.mono (hB k).1
  have hp (k) : (0 : ℝ) < (B k).card := by exact_mod_cast (hne k).card_pos
  have hlog (k : ℕ) (hk : k ≤ m) :
      log (B k).card ≤ 42 * R^6 * L + log (A - A).card := by
    have hc' : ((B k).card : ℝ) ≤ ((k : ℝ)+1)^X.card * (A - A).card := by
      exact_mod_cast (hB k).2.2
    have ht := log_le_log (hp k) hc'
    rw [log_mul (by positivity) hDp.ne', log_pow] at ht
    have hkm : log ((k : ℝ)+1) ≤ 42 * R * L :=
      (log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hm
    refine ht.trans (add_le_add_left ?_ _)
    calc
      _ ≤ R^5 * (42 * R * L) := mul_le_mul hx hkm
        (log_nonneg (by simp)) (by positivity)
      _ = _ := by ring
  have h0 := log_le_log hDp (show ((A - A).card : ℝ) ≤ (B 0).card by
    exact_mod_cast card_le_card (hB 0).1)
  obtain ⟨k, hk, hstep⟩ := slow_step (fun i => log (B i).card) m
    (log (1 + exp (-2*L) / (32*R))) (by
      dsimp only
      linarith only [hlog m le_rfl, h0, hbudget])
  refine ⟨B k, hne k, ?_, ?_⟩
  · have hd := log_le_log hDp hR
    rw [log_mul hRp.ne' hAp.ne'] at hd
    have hrl : R ≤ R^6 * L := (le_self_pow₀ hr (by decide : 6 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) hl)
    linarith only [hlog k hk.le, hd, log_le_sub_one_of_pos hRp, hrl]
  · have hc' : ((B k + (A - A)).card : ℝ) ≤ (B (k+1)).card := by
      exact_mod_cast card_le_card (hB k).2.1
    refine hc'.trans ((log_le_log_iff (hp _) (by have := hp k; positivity)).mp ?_)
    rw [log_mul (by positivity) (hp k).ne']
    exact sub_le_iff_le_add.mp hstep

end EntropySubgroups.Spectrum
