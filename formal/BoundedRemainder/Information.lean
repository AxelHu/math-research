import BoundedRemainder.Coding

/-!
Nonnegative information, data processing, and the cost of conditioning
on an arbitrary event. All quantities include the mass of their sample.
-/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {s : Finset Ω} {w : Ω → ℝ}

theorem revealed (s : Finset Ω) (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (K : Finset γ) (hk : ∀ x ∈ s, h x ∈ K) :
    (∑ a ∈ K, info (cell s h a) w f g) =
      entropy s w (join h f) + entropy s w (join h g) -
      entropy s w h - entropy s w (join h (join f g)) := by
  rw [chain s w h f K hk, chain s w h g K hk,
      chain s w h (join f g) K hk]
  simp only [info, sum_sub_distrib, sum_add_distrib]
  ring

theorem info_projection (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (g : Ω → β)
    (proj : α → γ) : info s w (proj ∘ f) g ≤ info s w f g := by
  let h := proj ∘ f
  have hk : ∀ x ∈ s, h x ∈ s.image h := fun _ hx => mem_image_of_mem _ hx
  have hsum : 0 ≤ ∑ a ∈ s.image h, info (cell s h a) w f g :=
    sum_nonneg fun a _ => info_nonneg (fun x hx => hw x (cell_sub _ _ _ hx)) f g
  have he₁ : entropy s w (join h f) = entropy s w f := by
    apply entropy_congr
    intro x _ y _
    exact ⟨fun e => (Prod.mk.inj e).2, fun e => by simp [join,h,e]⟩
  have he₂ : entropy s w (join h (join f g)) = entropy s w (join f g) := by
    apply entropy_congr
    intro x _ y _
    exact ⟨fun e => (Prod.mk.inj e).2, fun e =>
      Prod.ext (congrArg proj (Prod.mk.inj e).1) e⟩
  rw [revealed s w f g h _ hk, he₁, he₂] at hsum
  change info s w h g ≤ info s w f g
  unfold info
  linarith

theorem reveal_upper (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (K : Finset γ) (hk : ∀ x ∈ s, h x ∈ K) :
    (∑ a ∈ K, info (cell s h a) w f g) ≤ info s w f g + entropy s w h := by
  have ha := entropy_pair_upper hw h f
  have hb := entropy_pair_upper hw h g
  have hc : entropy s w (join f g) ≤ entropy s w (join h (join f g)) :=
    entropy_mono hw fun _ _ _ _ he => (Prod.mk.inj he).2
  rw [revealed s w f g h K hk, info]
  linarith

/-- Conditioning on a binary event, with no independence assumption. -/
theorem info_event (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (g : Ω → β)
    (event : Ω → Bool) :
    info (cell s event true) w f g ≤ info s w f g + mass s w * Real.log 2 := by
  have ht := reveal_upper hw f g event univ (fun _ _ => mem_univ _)
  have hl : info (cell s event true) w f g ≤ ∑ b, info (cell s event b) w f g :=
    single_le_sum (f := fun b => info (cell s event b) w f g)
      (fun _ _ => info_nonneg (fun x hx => hw x (cell_sub _ _ _ hx)) f g) (mem_univ true)
  refine hl.trans (ht.trans (add_le_add_right ?_ _))
  simpa using entropy_upper hw event univ (fun _ _ => mem_univ _)
    (univ_nonempty : (univ : Finset Bool).Nonempty)

/-- A refinement can give at most log k extra nats per unit mass. -/
theorem refine_upper (hw : ∀ x ∈ s, 0 < w x) (f : Ω → α) (g : Ω → β) (r : Ω → ℕ)
    {k : ℕ} (hk : 0 < k) (hr : ∀ x ∈ s, r x < k)
    (hd : ∀ x ∈ s, ∀ y ∈ s, f x = f y → r x = r y → g x = g y) :
    entropy s w g ≤ entropy s w f + mass s w * Real.log k := by
  have h₁ : entropy s w g ≤ entropy s w (join f r) := by
    apply entropy_mono hw
    intro x hx y hy he
    exact hd x hx y hy (Prod.mk.inj he).1 (Prod.mk.inj he).2
  have h₂ : entropy s w r ≤ mass s w * Real.log k := by
    simpa using entropy_upper hw r (range k) (fun x hx => mem_range.mpr (hr x hx))
      ⟨0, mem_range.mpr hk⟩
  exact h₁.trans ((entropy_pair_upper hw f r).trans (add_le_add_right h₂ _))

end BoundedRemainder
