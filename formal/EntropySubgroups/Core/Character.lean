import EntropySubgroups.Core.Difference
import EntropySubgroups.Core.Joint
import EntropySubgroups.Spectrum.Structure

/-!
# Extracting an informative character concentrated on a short arc

The typical set has probability at least one half. If every selected
coordinate had low entropy, the subgroup supplied by the small-doubling
argument would be too close in entropy distance.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss
open scoped Pointwise

namespace EntropySubgroups.Core

private theorem gap_budget {K L H h v r : ℝ} (hk : 0 ≤ K) (hl : 1 ≤ L)
    (hr : r ≤ exp (5 * (100 * (K+2))) ^ 5)
    (hv : v ≤ H + 100 * (K+2) + 64 * exp (5 * (100 * (K+2))) ^ 6 * L)
    (hh : h ≤ 2 * K + 2 + r * (2 * L)) :
    h + (v - H) / 2 < exp (6400 * (1+K)) * L := by
  let b := 100 * (K+2)
  let R := exp (5*b)
  change r ≤ R^5 at hr
  change v ≤ H + b + 64 * R^6 * L at hv
  have hb : 200 ≤ b := by unfold b; linarith
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hR : 1 ≤ R := one_le_exp_iff.mpr (by linarith)
  have hrL : r * L ≤ R^6 * L :=
    mul_le_mul_of_nonneg_right (hr.trans (pow_le_pow_right₀ hR (by decide))) hL.le
  have hbL : b ≤ R^6 * L := by
    have hbr : b ≤ R := by unfold R; linarith only [hb, add_one_le_exp (5*b)]
    exact (hbr.trans (le_self_pow₀ hR (by decide : 6 ≠ 0))).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have hbase : 2*K + 2 + b/2 ≤ b := by unfold b; linarith
  calc
    _ ≤ 35 * R^6 * L := by linarith only [hh, hv, hrL, hbL, hbase]
    _ ≤ exp b * R^6 * L := by
      have h35 : 35 ≤ exp b := by linarith only [hb, add_one_le_exp b]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h35 (by positivity)) hL.le
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ hL
      unfold R
      rw [← exp_nat_mul, ← exp_add, exp_lt_exp]
      norm_num
      unfold b
      linarith

/-- Finite-group character extraction, with the event and its mass kept
in label form so the same event can be used in a subsequent conditioning. -/
theorem exists_concentrated_character {Ω G : Type*} [Fintype Ω] [AddCommGroup G]
    [Fintype G] [DecidableEq G] (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {L : ℝ} (hL : 1 ≤ L)
    (hsep : Separated w Y (exp (6400 * (1 + doubling w Y)) * L)) :
    ∃ (χ : G →+ AddCircle (1 : ℝ)) (A : Finset G), L ≤ discreteEntropy w (χ ∘ Y) ∧
      (∀ a ∈ A, ∀ c ∈ A, ‖χ (a-c)‖ ≤ exp (-L)) ∧
      1/2 ≤ ∑ i, if Y i ∈ A then w i else 0 := by
  obtain ⟨A, hA, hmass, hsize, hdiff⟩ := exists_small_difference_set w Y hw hs
  obtain ⟨V, r, χ, hr, hv, hsmall, hfibre⟩ :=
    Spectrum.near_zero_characters A hA hdiff hL
  have hlarge : ∃ i, L ≤ discreteEntropy w (χ i ∘ Y) := by
    by_contra! hlow
    have hproj := projected_entropy_le w Y hw hs A hmass V χ hfibre (fun i => (hlow i).le)
    have hK : 0 ≤ doubling w Y := gain_nonneg w w Y Y hw hs hw hs
    have hvol := hv.trans (add_le_add_left hsize _)
    exact (gap_budget hK hL hr hvol hproj).not_ge (hsep V (by infer_instance))
  obtain ⟨i, hi⟩ := hlarge
  exact ⟨χ i, A, hi, fun _ ha _ hc => hsmall i _ (sub_mem_sub ha hc), hmass⟩

end EntropySubgroups.Core
