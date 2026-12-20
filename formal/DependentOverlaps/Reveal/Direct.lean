import DependentOverlaps.Reveal.Potential
import DependentOverlaps.Reveal.Words

/-!
Random reveal with the direct rate. There is no integer auxiliary
parameter or rounding error in this form.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α]

theorem coefficient_mul (a B z : ℝ) (hz : 0 < z) :
    coefficient (a*z) (B*z) = coefficient a B * z := by
  unfold coefficient
  rw [← neg_mul, mul_div_mul_right _ _ hz.ne']
  ring

/-- The random-reveal lemma in bits with the direct coefficient. -/
theorem random_reveal_direct {p : (ι → α) → ℝ} {e : Finset (ι → α)} {q : α → ℝ}
    {δ γ : ℝ} (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hq₀ : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (hg : 0 < γ)
    (hminor : ∀ i x, 0 < mass p univ {i} x → ∀ b,
      δ * q b ≤ slice p univ {i} x i b / mass p univ {i} x)
    (hs : ∀ t x, (∑ y ∈ fiber e t x, ∏ i ∈ t, q (y i)) ≤ (2 : ℝ)^(-γ * t.card)) :
    (∑ x ∈ e, p x) ≤
      (2 : ℝ)^(-(coefficient (bitRate δ γ) (bits (Fintype.card α)) * Fintype.card ι)) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)
    (-(coefficient (bitRate δ γ) (bits (Fintype.card α)) * Fintype.card ι))]
  rw [show Real.log 2 * -(coefficient (bitRate δ γ) (bits (Fintype.card α)) * Fintype.card ι)
    = -(coefficient (bitRate δ γ) (bits (Fintype.card α)) * Real.log 2 * Fintype.card ι)
      by ring, ← coefficient_mul _ _ _ hl, bitRate_mul, bits_mul]
  have hr := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ)
  have hr' := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hg)
  have hpos : ∀ x ∈ positivePart p univ, 0 < p x := fun _ h => (mem_positivePart.mp h).2
  have he : positivePart p e ⊆ positivePart p univ :=
    fun x hx => mem_positivePart.mpr ⟨mem_univ x,(mem_positivePart.mp hx).2⟩
  have hm : Minorizes p (positivePart p univ) q δ := by
    intro i x hx b
    have h := mass_pos hpos {i} hx
    rw [mass_part hp] at h ⊢
    rw [slice_part hp]
    exact (le_div_iff₀ h).mp (hminor i x h b)
  rw [← sum_positivePart hp e]
  by_cases hE : 0 < ∑ x ∈ positivePart p e, p x
  · obtain ⟨h,h'⟩ := mixture_bounds hd hd' hr hr'
    have hs' (t : Finset ι) (x) :
        (∑ y ∈ fiber (positivePart p e) t x, ∏ i ∈ t, q (y i)) ≤ ((2 : ℝ)^(-γ)) ^ t.card := by
      rw [fiber_part, ← Real.rpow_mul_natCast (by norm_num)]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => prod_nonneg fun _ _ => hq₀ _)).trans (hs t x)
    have h1' := (sum_positivePart hp univ).trans h1
    have hc := (conditioned hpos h1' he hE).sections hm hq hd.le h h' hs' univ
    simpa only [card_univ, rate] using hc.direct hE (conditioned_cost hpos h1' he hE)
  exact (not_lt.mp hE).trans (Real.exp_pos _).le

variable {w : (ι → α) → ℝ} {q : α → ℝ} {δ : ℝ}

theorem PairBound.direct {e : Finset (ι → α)} {γ : ℝ}
    (h : PairBound w q δ) (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x)
    (hq₀ : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (hg : 0 < γ)
    (hs : ∀ t x, (∑ y ∈ fiber e t x, ∏ i ∈ t, q (y i)) ≤ (2 : ℝ)^(-γ * t.card)) :
    (∑ x ∈ e, w x) / (∑ x, w x) ≤
      (2 : ℝ)^(-(coefficient (bitRate δ γ) (bits (Fintype.card α)) * Fintype.card ι)) := by
  have h1 : ∑ x, w x / (∑ y, w y) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  have hb := random_reveal_direct (fun x => div_nonneg (hw x) hZ.le) h1
    hq₀ hq hd hd' hg ((h.scale hZ).conditional hq) hs
  simpa only [div_eq_mul_inv, ← sum_mul] using hb

variable {β : Type*} {P : List β → ℝ} {C : ℝ}

theorem Quasi.words_direct (h : Quasi P C) {κ : Type*} {t : Finset κ} {a : κ → ℝ}
    {w : κ → (ι → α) → List β} {spell : α → List β} {e : Finset (ι → α)}
    {γ : ℝ}
    (ha : ∀ z ∈ t, 0 ≤ a z)
    (hctx : ∀ z ∈ t, ∀ i x, ∃ u v, ∀ b, w z (Function.update x i b) = u ++ spell b ++ v)
    (hZ : 0 < ∑ x, ∑ z ∈ t, a z * P (w z x)) (hq : ∑ b, P (spell b) = 1)
    (hg : 0 < γ)
    (hs : ∀ u x, (∑ y ∈ fiber e u x, ∏ i ∈ u, P (spell (y i))) ≤ (2 : ℝ)^(-γ * u.card)) :
    (∑ x ∈ e, ∑ z ∈ t, a z * P (w z x)) / (∑ x, ∑ z ∈ t, a z * P (w z x)) ≤
      (2 : ℝ)^(-(coefficient (bitRate (C^4)⁻¹ γ) (bits (Fintype.card α)) * Fintype.card ι)) := by
  have hC := zero_lt_one.trans_le h.one_le
  have hn (x) : 0 ≤ ∑ z ∈ t, a z * P (w z x) :=
    sum_nonneg fun z hz => mul_nonneg (ha z hz) (h.nonneg _)
  exact (h.pair_sum ha hctx).direct hn hZ (fun _ => h.nonneg _) hq
    (inv_pos.mpr (pow_pos hC 4)) (inv_le_one_of_one_le₀ (one_le_pow₀ h.one_le)) hg hs

end DependentOverlaps.Reveal
