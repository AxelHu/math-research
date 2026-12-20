import DependentOverlaps.Reveal.Rate
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
The counting measure on pairs consisting of a subset and a distinguished
element of that subset has a uniform second marginal after erasure.
-/

noncomputable section
namespace DependentOverlaps.Reveal

open Finset

variable {ι : Type*}

theorem erase_double_sum [DecidableEq ι] (s : Finset ι) (j : ℕ) (g : Finset ι → ℝ) :
    (∑ t ∈ s.powersetCard (j+1), ∑ i ∈ t, g (t.erase i)) =
      ((s.card - j : ℕ) : ℝ) * ∑ t ∈ s.powersetCard j, g t := by
  calc
    _ = ∑ t ∈ s.powersetCard j, ∑ _i ∈ s \ t, g t := by
      rw [sum_sigma' (σ := fun _ : Finset ι => ι) _ (fun t => t),
        sum_sigma' (σ := fun _ : Finset ι => ι) _ (fun t => s \ t)]
      refine sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩)
        (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨t,i⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2,
          Nat.add_sub_cancel]⟩, h.1.1 h.2, notMem_erase _ _⟩
      · rintro ⟨t,i⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2,
          h.1.2]⟩, mem_insert_self _ _⟩
      · rintro ⟨t,i⟩ h
        have hi : i ∈ t := (mem_sigma.mp h).2
        simp only [insert_erase hi]
      · rintro ⟨t,i⟩ h
        have hi : i ∉ t := (mem_sdiff.mp (mem_sigma.mp h).2).2
        simp only [erase_insert hi]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl (fun t ht => ?_)
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs, hc]

def layer (s : Finset ι) (g : Finset ι → ℝ) (j : ℕ) : ℝ :=
  (∑ t ∈ s.powersetCard j, g t) / s.card.choose j

variable {s : Finset ι} {j : ℕ}

theorem layer_zero (s : Finset ι) (g : Finset ι → ℝ) : layer s g 0 = g ∅ := by
  simp [layer]

theorem layer_total (g : Finset ι → ℝ) (hj : j ≤ s.card) :
    (∑ t ∈ s.powersetCard j, g t) = (s.card.choose j : ℝ) * layer s g j := by
  unfold layer
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')).symm

theorem erase_total [DecidableEq ι] (g : Finset ι → ℝ) (hj : j ≤ s.card) :
    (∑ t ∈ s.powersetCard (j+1), ∑ i ∈ t, g (t.erase i)) =
      (s.card.choose (j+1) : ℝ) * ((j : ℝ)+1) * layer s g j := by
  have he : (s.card.choose (j+1) : ℝ) * ((j : ℝ)+1) =
      (s.card.choose j : ℝ) * ((s.card - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq s.card j
  rw [erase_double_sum, layer_total g hj, he]
  ring

theorem same_total (g : Finset ι → ℝ) (hj : j+1 ≤ s.card) :
    (∑ t ∈ s.powersetCard (j+1), ∑ _i ∈ t, g t) =
      (s.card.choose (j+1) : ℝ) * ((j : ℝ)+1) * layer s g (j+1) := by
  calc
    _ = ∑ t ∈ s.powersetCard (j+1), ((j : ℝ)+1) * g t := by
      refine sum_congr rfl (fun t ht => ?_)
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2, Nat.cast_succ]
    _ = _ := by
      rw [← mul_sum, layer_total g hj]
      ring

end DependentOverlaps.Reveal
