import EntropySubgroups.Section.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Finite entropy gain under mixing

Coarse-graining to any two cells decreases the entropy gain. We prove this
using the perspective of `Real.negMulLog`, with the zero-mass cells included.
The strong concavity of binary entropy then gives the sharp quadratic bound.
-/

noncomputable section

open Finset Real EntropySubgroups.Section

namespace PrimeEntropy.Shift

variable {α : Type*}

/-- Mixture with mass `θ` on the second input. -/
def mix (θ : ℝ) (P Q : α → ℝ) (x : α) : ℝ := (1 - θ) * P x + θ * Q x

/-- Total variation distance, half of the ℓ¹ distance. -/
def tv [Fintype α] (P Q : α → ℝ) : ℝ := (∑ x, |P x - Q x|) / 2

private lemma recover {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) : u * (x / u) = x := by
  by_cases hu : u = 0
  · have hz : x = 0 := by linarith
    simp [hz]
  exact mul_div_cancel₀ _ hu

private lemma perspective_mix {x y u v a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * u * negMulLog (x / u) + b * v * negMulLog (y / v) ≤
      (a * u + b * v) * negMulLog ((a * x + b * y) / (a * u + b * v)) := by
  have hu := hx.trans hxu
  have hv := hy.trans hyv
  have hau := mul_nonneg ha hu
  have hbv := mul_nonneg hb hv
  let m := a * u + b * v
  have hm : 0 ≤ m := add_nonneg hau hbv
  rcases hm.eq_or_lt with h | h
  · change 0 = a * u + b * v at h
    rw [← h, show a * u = 0 by linarith, show b * v = 0 by linarith]
    simp
  have hc := concaveOn_negMulLog.2
    (Set.mem_Ici.mpr <| div_nonneg hx hu) (Set.mem_Ici.mpr <| div_nonneg hy hv)
    (div_nonneg hau h.le) (div_nonneg hbv h.le)
    (by rw [← add_div]; exact div_self h.ne')
  simp only [smul_eq_mul] at hc
  have he : a * u / m * (x / u) + b * v / m * (y / v) = (a * x + b * y) / m := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      mul_assoc, mul_assoc b, recover hx hxu, recover hy hyv]
  rw [he, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at hc
  exact (div_le_iff₀ h).mp hc |>.trans_eq (mul_comm _ _)

private lemma sum_perspective (s : Finset α) (P : α → ℝ) (hp : ∀ x, 0 ≤ P x) :
    (∑ x ∈ s, P x) * (∑ x ∈ s, negMulLog (P x / ∑ i ∈ s, P i)) =
      (∑ x ∈ s, negMulLog (P x)) - negMulLog (∑ x ∈ s, P x) := by
  let u := ∑ x ∈ s, P x
  have hu : 0 ≤ u := sum_nonneg fun i _ => hp i
  have hr (x : α) (hx : x ∈ s) : u * (P x / u) = P x :=
    recover (hp x) (single_le_sum (fun i _ => hp i) hx)
  have hs : (∑ x ∈ s, P x / u) * negMulLog u = negMulLog u := by
    rw [← sum_div]
    change u / u * negMulLog u = negMulLog u
    rcases hu.eq_or_lt with h | h
    · simp [← h]
    rw [div_self h.ne', one_mul]
  have he : ∑ x ∈ s, negMulLog (P x) =
      ∑ x ∈ s, ((P x / u) * negMulLog u + u * negMulLog (P x / u)) := by
    apply sum_congr rfl
    intro x hx
    rw [← negMulLog_mul, hr x hx]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hs] at he
  rw [he, add_sub_cancel_left]

private theorem cell_gain {P Q : α → ℝ} {θ : ℝ} (s : Finset α)
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * ((∑ x ∈ s, negMulLog (P x)) - negMulLog (∑ x ∈ s, P x)) +
      θ * ((∑ x ∈ s, negMulLog (Q x)) - negMulLog (∑ x ∈ s, Q x)) ≤
      (∑ x ∈ s, negMulLog (mix θ P Q x)) - negMulLog (∑ x ∈ s, mix θ P Q x) := by
  have hM : ∀ x, 0 ≤ mix θ P Q x := fun x =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hP x)) (mul_nonneg h0 (hQ x))
  rw [← sum_perspective s _ hP, ← sum_perspective s _ hQ, ← sum_perspective s _ hM,
    ← mul_assoc, ← mul_assoc θ, mul_sum s _ ((1 - θ) * ∑ i ∈ s, P i),
    mul_sum s _ (θ * ∑ i ∈ s, Q i), mul_sum s _ (∑ i ∈ s, mix θ P Q i),
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  simp only [mix, sum_add_distrib, ← mul_sum]
  exact perspective_mix (hP x) (hQ x) (single_le_sum (fun i _ => hP i) hx)
    (single_le_sum (fun i _ => hQ i) hx) (sub_nonneg.mpr h1) h0

variable [Fintype α] {P Q : α → ℝ} {θ : ℝ}

theorem mix_isLaw (hP : IsLaw P) (hQ : IsLaw Q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IsLaw (mix θ P Q) := by
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hP.1 x))
    (mul_nonneg h0 (hQ.1 x)), ?_⟩
  simp [mix, sum_add_distrib, ← mul_sum, hP.2, hQ.2]

theorem H_eq_sum_negMulLog (P : α → ℝ) : H P = ∑ x, negMulLog (P x) := by
  simp only [H, negMulLog, neg_mul, mul_neg]

theorem mass_mem (hP : IsLaw P) (s : Finset α) :
    (∑ x ∈ s, P x) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg (fun i _ => hP.1 i),
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => hP.1 i)).trans_eq hP.2⟩

private theorem split_H [DecidableEq α] (hP : IsLaw P) (s : Finset α) :
    ((∑ x ∈ s, negMulLog (P x)) - negMulLog (∑ x ∈ s, P x)) +
      ((∑ x ∈ sᶜ, negMulLog (P x)) - negMulLog (∑ x ∈ sᶜ, P x)) =
        H P - binEntropy (∑ x ∈ s, P x) := by
  have hc := sum_add_sum_compl s P
  rw [hP.2] at hc
  rw [sub_add_sub_comm, sum_add_sum_compl, H_eq_sum_negMulLog,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← eq_sub_of_add_eq' hc]

/-- Data processing for the entropy gain under a binary mixture. -/
theorem binary_gain_le (hP : IsLaw P) (hQ : IsLaw Q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (s : Finset α) :
    binEntropy ((1 - θ) * (∑ x ∈ s, P x) + θ * (∑ x ∈ s, Q x)) -
      ((1 - θ) * binEntropy (∑ x ∈ s, P x) + θ * binEntropy (∑ x ∈ s, Q x)) ≤
      H (mix θ P Q) - ((1 - θ) * H P + θ * H Q) := by
  classical
  have h := add_le_add (cell_gain s hP.1 hQ.1 h0 h1) (cell_gain sᶜ hP.1 hQ.1 h0 h1)
  rw [add_add_add_comm, ← mul_add, ← mul_add, split_H hP s, split_H hQ s,
    split_H (mix_isLaw hP hQ h0 h1) s] at h
  have hm : (∑ x ∈ s, mix θ P Q x) =
      (1 - θ) * (∑ x ∈ s, P x) + θ * (∑ x ∈ s, Q x) := by
    simp only [mix, sum_add_distrib, ← mul_sum]
  rw [hm] at h
  linarith

/-- The curvature estimate includes both endpoints by continuity. -/
theorem binEntropy_strong_concave :
    ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => binEntropy x + 2 * x ^ 2) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun x => log (1 - x) - log x + 4 * x)
    (f'' := fun x => -1 / (1 - x) - 1 / x + 4)
    (by fun_prop) ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).add
      (((hasDerivAt_id' x).pow 2).const_mul 2) using 1
    ring
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    apply HasDerivAt.hasDerivWithinAt
    have h := (((hasDerivAt_id' x).const_sub 1).log (sub_ne_zero.mpr hx.2.ne')).sub
      ((hasDerivAt_id' x).log hx.1.ne')
    simpa only [mul_one] using h.add ((hasDerivAt_id' x).const_mul 4)
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  have hx' := sub_pos.mpr hx.2
  have hx0 := hx.1
  field_simp
  nlinarith [sq_nonneg (2 * x - 1)]

/-- Sharp quadratic mixing gain, tested against an arbitrary event. -/
theorem pinsker (hP : IsLaw P) (hQ : IsLaw Q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (s : Finset α) :
    (1 - θ) * H P + θ * H Q +
      2 * θ * (1 - θ) * ((∑ x ∈ s, P x) - ∑ x ∈ s, Q x) ^ 2 ≤ H (mix θ P Q) := by
  have h := binEntropy_strong_concave.2 (mass_mem hP s) (mass_mem hQ s)
    (sub_nonneg.mpr h1) h0 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  linarith [binary_gain_le hP hQ h0 h1 s]

theorem tv_eq_sum (hP : IsLaw P) (hQ : IsLaw Q) :
    tv P Q = ∑ x, if Q x ≤ P x then P x - Q x else 0 := by
  have ha : ∀ x, |P x - Q x| =
      2 * (if Q x ≤ P x then P x - Q x else 0) - (P x - Q x) := by
    intro x
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  simp only [tv, ha, sum_sub_distrib, ← mul_sum, hP.2, hQ.2]
  ring

/-- The same bound in terms of total variation. -/
theorem pinsker_tv (hP : IsLaw P) (hQ : IsLaw Q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * H P + θ * H Q + 2 * θ * (1 - θ) * (tv P Q) ^ 2 ≤ H (mix θ P Q) := by
  have h := pinsker hP hQ h0 h1 (univ.filter fun x => Q x ≤ P x)
  rw [← sum_sub_distrib, sum_filter] at h
  rw [tv_eq_sum hP hQ]
  exact h

theorem tv_nonneg (P Q : α → ℝ) : 0 ≤ tv P Q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

/-- Any upper bound on all the masses is at least the exponential min-entropy bound. -/
theorem exp_neg_H_le {m : ℝ} (hP : IsLaw P) (hm : ∀ x, P x ≤ m) :
    exp (-H P) ≤ m := by
  have hpos : 0 < m := by
    by_contra! h
    have he : ∑ i, P i ≤ 0 := sum_nonpos fun i _ => (hm i).trans h
    rw [hP.2] at he
    norm_num at he
  apply (le_log_iff_exp_le hpos).mp
  have h : ∑ x, P x * (-log m) ≤ H P := by
    refine sum_le_sum fun x _ => ?_
    rcases (hP.1 x).eq_or_lt with hz | hz
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hz (hm x))) hz.le
  rw [← sum_mul, hP.2, one_mul] at h
  linarith

/-- Equal-entropy mixtures. It suffices to dominate each atom by total variation. -/
theorem pinsker_exp (hP : IsLaw P) (hQ : IsLaw Q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (he : H Q = H P) (hm : ∀ x, P x ≤ tv P Q) :
    H P + 2 * θ * (1 - θ) * exp (-2 * H P) ≤ H (mix θ P Q) := by
  have h := pinsker_tv hP hQ h0 h1
  rw [he, show (1 - θ) * H P + θ * H P = H P by ring] at h
  rw [show -2 * H P = -H P + -H P by ring, exp_add, ← sq]
  refine le_trans ?_ h
  have ht : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  gcongr
  exact exp_neg_H_le hP hm

end PrimeEntropy.Shift
