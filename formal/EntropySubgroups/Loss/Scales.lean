import EntropySubgroups.Loss.Row
import EntropySubgroups.Residue.Range
import EntropySubgroups.Theta.Dual

/-!
# Distance to the endpoints of the entropy interval

A scale close to either endpoint in entropy has either bounded width
or bounded period divided by width. The larger width need not be
assumed to correspond to the larger entropy.
-/

noncomputable section

open Real
namespace EntropySubgroups.Loss
open Theta Residue

private theorem entropy_upper (p : ℕ) [NeZero p] {s t : ℝ}
    (ht : 0 < t) (hts : t ≤ s) : h p t ≤ log (partition s) + 1 := by
  refine (residue_le p ht).trans (add_le_add
    (log_le_log (partition_pos ht) (partition_mono ht hts)) ?_)
  rw [div_le_iff₀ (by positivity : 0 < 2*t^2)]
  have h : moment t ≤ t^2 := law_second_le ht
  linarith only [h, sq_nonneg t]

theorem scale_dichotomy :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (p : ℕ) [NeZero p] (s t R : ℝ), 0 < s → 0 < t → t ≤ s →
      0 ≤ R → min (max (h p s) (h p t)) (log p - max (h p s) (h p t)) ≤ R →
      s ≤ L * exp R ∨ 1+(p:ℝ)/s ≤ L * exp R := by
  obtain ⟨C,hC,hup⟩ := partition_bound
  let L := 6 + 2*C*exp 1
  have hL : 6 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L, by linarith only [hL], ?_⟩
  intro p inst s t R hs ht hts hR h
  have hp : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have he : 1 ≤ exp R := one_le_exp_iff.mpr hR
  have h6 : 6 * exp R ≤ L * exp R := mul_le_mul_of_nonneg_right hL (exp_pos _).le
  rcases le_total s 1 with hsm | hsm
  · left
    linarith only [h6,hsm,he]
  rcases min_le_iff.mp h with h | h
  · have hmin : min s (p:ℝ) ≤ 5 * exp R := by
      have hh := (h_lower p hs).trans ((le_max_left _ _).trans h)
      have hlog : log (min s (p:ℝ)) ≤ log 5 + R := by linarith only [hh]
      simpa only [exp_log (lt_min hs hp), exp_add, exp_log (by norm_num : (0:ℝ)<5)]
        using exp_le_exp.mpr hlog
    rcases min_le_iff.mp hmin with hl | hl
    · left
      linarith only [hl,h6,he]
    · right
      have hdiv := div_le_self hp.le hsm
      linarith only [hl, h6, he, hdiv]
  · have hu := max_le (entropy_upper p hs le_rfl) (entropy_upper p ht hts)
    have hlog : log p ≤ log (partition s) + 1 + R := by linarith only [h,hu]
    have h' := exp_le_exp.mpr hlog
    rw [exp_log hp, exp_add, exp_add, exp_log (partition_pos hs)] at h'
    have hb : partition s ≤ 2*C*s := (hup s hs).trans (by nlinarith only [hsm,hC])
    have hp' := h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (exp_pos _).le) (exp_pos _).le)
    have hdiv : (p:ℝ)/s ≤ 2*C*exp 1*exp R := by
      rw [div_le_iff₀ hs]
      linarith only [hp']
    right
    unfold L
    linarith only [hdiv, he]

end EntropySubgroups.Loss
