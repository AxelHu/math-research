import EntropySlopes.CurveProfile

/-!
# Summing a weak one-third bound without a scale cutoff loss

Peel the lightest level. This is the layer-cake integral evaluated on
a finite list of heights, with the exact factor 3/2.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α : Type*} {δ R M : ℝ}

theorem layer_step {a b n : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hR : 0 ≤ R)
    (hc : 0 < a → δ*a*n ≤ R) :
    2 * δ * n * (a^3-b^3) ≤ 3 * R * (a^2-b^2) := by
  have hn := hb.trans ha
  rcases hn.eq_or_lt with hzero | hpos
  · have hz : b = 0 := le_antisymm (ha.trans_eq hzero.symm) hb
    rw [hz,← hzero]
    norm_num
  have hl : b^3 ≤ a^3 := pow_le_pow_left₀ hb ha 3
  have hm := mul_le_mul_of_nonneg_right (hc hpos) (sub_nonneg.mpr hl)
  have hrem : 0 ≤ R * (a-b)^2 * (a+2*b) := by positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hm,hrem]

theorem layer_sum {A : α → ℝ} {S : Finset α} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hupper : ∀ i ∈ S, A i ≤ M^3)
    (hweak : ∀ t : ℝ, 0 < t → ∀ U ⊆ S, (∀ i ∈ U, t^3 ≤ A i) →
      δ * t * U.card ≤ R)
    (T : Finset α) (hT : T ⊆ S) (b : ℝ) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hlower : ∀ i ∈ T, b^3 ≤ A i) :
    2 * δ * (∑ i ∈ T, (A i - b^3)) ≤ 3 * R * (M^2-b^2) := by
  classical
  induction T using Finset.strongInductionOn generalizing b with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h0 | hp
    · rw [h0,sum_empty,mul_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hb hbM 2))
    obtain ⟨i,hi,hmin⟩ := exists_min_image T A hp
    have hx : 0 ≤ A i := le_trans (by positivity) (hlower i hi)
    let a := A i ^ ((3:ℕ) : ℝ)⁻¹
    have ha : 0 ≤ a := Real.rpow_nonneg hx _
    have he : a^3 = A i := Real.rpow_inv_natCast_pow hx (by decide)
    have hab : b ≤ a := (pow_le_pow_iff_left₀ hb ha (n := 3) (by decide)).mp
      ((hlower i hi).trans_eq he.symm)
    have haM : a ≤ M := (pow_le_pow_iff_left₀ ha hM (n := 3) (by decide)).mp
      (he.trans_le (hupper i (hT hi)))
    have hlow (j : α) (hj : j ∈ T) : a^3 ≤ A j := he.trans_le (hmin j hj)
    have hsmall := ih _ (erase_ssubset hi) ((erase_subset i T).trans hT) a ha haM
      (fun j hj => hlow j (mem_of_mem_erase hj))
    have hstep := layer_step hb hab hR (fun h => hweak a h T hT hlow)
    have hid := sum_erase_add T (fun j => A j - a^3) hi
    dsimp at hid
    rw [← he,sub_self,add_zero] at hid
    rw [hid] at hsmall
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hsmall ⊢
    linarith only [hsmall,hstep]

theorem sum_of_weak_third {A : α → ℝ} {S : Finset α} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hupper : ∀ i ∈ S, A i ≤ M^3) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hweak : ∀ t : ℝ, 0 < t → ∀ U ⊆ S, (∀ i ∈ U, t^3 ≤ A i) →
      δ * t * U.card ≤ R) :
    δ * (∑ i ∈ S, A i) ≤ 3/2 * R * M^2 := by
  have h := layer_sum hM hR hupper hweak S (Subset.refl _) 0 le_rfl hM
    (fun i hi => by simpa using hA i hi)
  norm_num at h
  linarith only [h]

end EntropySlopes
