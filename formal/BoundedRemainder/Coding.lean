import BoundedRemainder.Entropy

/-! A finite coding inequality and its consequences. -/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {s t : Finset Ω} {w : Ω → ℝ}

theorem coding (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (K : Finset α)
    (hk : ∀ x ∈ s, f x ∈ K) (z : α → ℝ)
    (hz : ∀ i ∈ K, 0 < z i) (hn : ∑ i ∈ K, z i = 1) :
    entropy s w f ≤ ∑ x ∈ s, w x * (-Real.log (z (f x))) := by
  by_cases hs : s.Nonempty
  · let a (i : α) := mass (cell s f i) w
    have ha (i : α) : 0 ≤ a i := mass_nonneg fun x hx => hw x (cell_sub _ _ _ hx)
    have hh : 0 < mass s w := mass_pos hw hs
    have hsum : ∑ i ∈ K, a i = mass s w := mass_by_cells s w f K hk
    have h (i : α) (hi : i ∈ K) :
        a i * (Real.log (mass s w) - Real.log (a i)) ≤
          a i * (-Real.log (z i)) + (mass s w * z i - a i) := by
      have hu := EntropyTangents.log_support (ha i) (mul_pos hh (hz i hi))
      rw [Real.log_mul hh.ne' (hz i hi).ne'] at hu
      linarith
    have total := sum_le_sum h
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hn, hsum,
      mul_one, sub_self, add_zero] at total
    rw [entropy, sum_by_cells s w f K hk
      (fun i => Real.log (mass s w) - Real.log (a i)),
      sum_by_cells s w f K hk (fun i => -Real.log (z i))]
    exact total
  · simp [not_nonempty_iff_eq_empty.mp hs, entropy]

theorem entropy_upper (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (K : Finset α)
    (hk : ∀ x ∈ s, f x ∈ K) (hK : K.Nonempty) :
    entropy s w f ≤ mass s w * Real.log K.card := by
  have hp : 0 < (K.card : ℝ) := by exact_mod_cast card_pos.mpr hK
  have hsum : ∑ _i ∈ K, (K.card:ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
  have h := coding hw f K hk (fun _ => (K.card:ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr hp) hsum
  simpa only [Real.log_inv, neg_neg, ← sum_mul, mass] using h

theorem conditional_cost (hw : ∀ x ∈ s, 0 < w x) (ht : t ⊆ s) (f : Ω → α) :
    entropy t w f ≤
      ∑ x ∈ t, w x * (Real.log (mass s w) - Real.log (mass (cell s f (f x)) w)) := by
  by_cases hs : s.Nonempty
  · have hp := mass_pos hw hs
    let K := s.image f
    have hk : ∀ x ∈ s, f x ∈ K := fun _ hx => mem_image_of_mem _ hx
    let z (i : α) := mass (cell s f i) w * (mass s w)⁻¹
    have hz : ∀ i ∈ K, 0 < z i :=
      fun _ hi => mul_pos (cell_pos hw hi) (inv_pos.mpr hp)
    have hn : ∑ i ∈ K, z i = 1 := by
      unfold z
      rw [← sum_mul, mass_by_cells s w f K hk, mul_inv_cancel₀ hp.ne']
    refine (coding (fun x hx => hw x (ht hx)) f K
      (fun x hx => hk x (ht hx)) z hz hn).trans (le_of_eq ?_)
    refine sum_congr rfl fun x hx => ?_
    unfold z
    rw [Real.log_mul (cell_pos hw (hk x (ht hx))).ne' (inv_pos.mpr hp).ne',
      Real.log_inv]
    ring
  · have he : t = ∅ := not_nonempty_iff_eq_empty.mp fun h => hs (h.mono ht)
    simp [he, entropy]

theorem info_nonneg (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (g : Ω → β) :
    0 ≤ info s w f g := by
  let K := s.image f
  have hk : ∀ x ∈ s, f x ∈ K := fun _ hx => mem_image_of_mem _ hx
  rw [info, chain s w f g K hk, add_sub_add_left_eq_sub, sub_nonneg]
  rw [entropy, ← sum_fiberwise_of_maps_to hk]
  exact sum_le_sum fun a _ => conditional_cost hw (cell_sub s f a) g

theorem entropy_pair_upper (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (g : Ω → β) :
    entropy s w (join f g) ≤ entropy s w f + entropy s w g :=
  sub_nonneg.mp (info_nonneg hw f g)

theorem info_comm (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) :
    info s w f g = info s w g f := by
  rw [info, info, entropy_comm s w f g, add_comm]

end BoundedRemainder
