import BoundedRemainder.Moments

/-!
A binary event restricts the sample without requiring that the event
be determined by the word. This also handles a dominated sublaw by
splitting the weight of each word into two parts.
-/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

theorem restriction_moment (hw : ∀ x ∈ s, 0 < w x) {p p₀ m : ℕ}
    (hp₀ : 0 < p₀) (R : Ω → ℕ) (hr : ∀ x ∈ s, R x < p^m)
    (E : Ω → Bool) :
    let t := cell s E true
    ∑ n ∈ range m, ∑ x ∈ t,
      w x * (digitProfile s w R p p₀ n x - digitProfile t w R p p₀ n x)^2 ≤
      4 * p₀ * info s w R E := by
  let t := cell s E true
  rw [← reverse_chain w R E p m hr, mul_sum]
  refine sum_le_sum fun n _ => ?_
  let f := fun x => digit p n (R x) % p₀
  let B := tailWord p n ∘ R
  have hf : ∀ x ∈ s, f x ∈ range p₀ := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp₀)
  have hh := profile_moment hw hf B (join B E) (fun _ _ _ _ e => (Prod.mk.inj e).1)
  rw [card_range] at hh
  have hproj : loss s w f B E ≤ loss s w (digit p n ∘ R) B E :=
    loss_proj hw _ _ _ (fun r => r % p₀)
  have he : ∀ x ∈ t, profile t w f B x = profile s w f (join B E) x := by
    intro x hx
    have he' : E x = true := (mem_filter.mp hx).2
    have hcell : cell t B (B x) = cell s (join B E) (join B E x) := by
      ext y
      simp only [t, cell, mem_filter, join, Prod.mk.injEq, he']
      tauto
    rw [profile, profile, hcell]
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hproj (by positivity)))
  change (∑ x ∈ t, w x * (profile s w f B x - profile t w f B x)^2) ≤ _
  apply le_trans (b := ∑ x ∈ t, w x * (profile s w f B x - profile s w f (join B E) x)^2)
  · exact le_of_eq (sum_congr rfl fun x hx => by rw [he x hx])
  exact sum_le_sum_of_subset_of_nonneg (cell_sub _ _ _) fun x hx _ =>
    mul_nonneg (hw x hx).le (sq_nonneg _)

theorem binary_cost (hw : ∀ x ∈ s, 0 < w x) (R : Ω → ℕ) (E : Ω → Bool) :
    info s w R E ≤ mass s w * Real.log 2 := by
  have h₁ : entropy s w R ≤ entropy s w (join R E) :=
    entropy_mono hw fun _ _ _ _ e => (Prod.mk.inj e).1
  have h₂ : entropy s w E ≤ mass s w * Real.log 2 := by
    simpa using entropy_upper hw E univ (fun _ _ => mem_univ _)
      (univ_nonempty : (univ : Finset Bool).Nonempty)
  unfold info
  linarith

/-- Squared transport error for the restricted profiles themselves.
Each end uses the profile associated to its own restricted law.
Stationarity is only assumed on the original sample. -/
theorem restricted_transport (hw : ∀ x ∈ s, 0 < w x) {p p₀ m a : ℕ} (hp : 0 < p)
    (hp₀ : 0 < p₀) (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < p^m)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m])
    (hstat : SameLaw s w R R') (E : Ω → Bool) :
    let t := cell s E true
    ∑ n ∈ range m, ∑ x ∈ t,
      w x * (digitProfile t w R p p₀ n x - digitProfile t w R' p p₀ n x)^2 ≤
      48 * p₀ * info s w R Z + 24 * p₀ * mass s w * Real.log 2 := by
  let t := cell s E true
  have hr' : ∀ x ∈ s, R' x < p^m := by
    intro x hx
    by_contra hbad
    let bad (r : ℕ) : ℝ := if r < p^m then 0 else 1
    have hz : ∑ y ∈ s, w y * bad (R y) = 0 :=
      sum_eq_zero fun y hy => by simp [bad, hr y hy]
    have hpos : 0 < ∑ y ∈ s, w y * bad (R' y) := by
      have ht : w x * bad (R' x) ≤ ∑ y ∈ s, w y * bad (R' y) :=
        single_le_sum (f := fun y => w y * bad (R' y))
          (fun y hy => mul_nonneg (hw y hy).le (by unfold bad; split <;> norm_num)) hx
      exact lt_of_lt_of_le (by simpa [bad, hbad] using hw x hx) ht
    exact hpos.ne ((hstat bad).symm.trans hz).symm
  have ha := restriction_moment hw hp₀ R hr E
  have hb := restriction_moment hw hp₀ R' hr' E
  have hc' := transport_moment hw hp hp₀ hd hc Z hr h hstat
  have h₁ := binary_cost hw R E
  have h₂ := binary_cost hw R' E
  let d (n : ℕ) := digitProfile s w R p p₀ n
  let e (n : ℕ) := digitProfile s w R' p p₀ n
  let d' (n : ℕ) := digitProfile t w R p p₀ n
  let e' (n : ℕ) := digitProfile t w R' p p₀ n
  have hpt (n : ℕ) :
      ∑ x ∈ t, w x * (d' n x - e' n x)^2 ≤
        3 * (∑ x ∈ t, w x * (d n x - d' n x)^2) +
        3 * (∑ x ∈ t, w x * (e n x - e' n x)^2) +
        3 * (∑ x ∈ s, w x * (d n x - e n x)^2) := by
    have hm : (∑ x ∈ t, w x * (d n x - e n x)^2) ≤
              ∑ x ∈ s, w x * (d n x - e n x)^2 :=
      sum_le_sum_of_subset_of_nonneg (cell_sub _ _ _) fun x hx _ =>
        mul_nonneg (hw x hx).le (sq_nonneg _)
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hm (by norm_num)) _)
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have h₀ := (hw x (cell_sub _ _ _ hx)).le
    linarith [mul_nonneg h₀ (sq_nonneg ((d' n x - d n x) - (d n x - e n x))),
      mul_nonneg h₀ (sq_nonneg ((d n x - e n x) - (e n x - e' n x))),
      mul_nonneg h₀ (sq_nonneg ((e n x - e' n x) - (d' n x - d n x)))]
  have hsum := sum_le_sum (s := range m) fun n _ => hpt n
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have h₁' := ha.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₂' := hb.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  exact hsum.trans (by
    change 3 * (∑ n ∈ range m, ∑ x ∈ t, w x * (d n x - d' n x)^2) +
      3 * (∑ n ∈ range m, ∑ x ∈ t, w x * (e n x - e' n x)^2) +
      3 * (∑ n ∈ range m, ∑ x ∈ s, w x * (d n x - e n x)^2) ≤ _
    linarith)

end BoundedRemainder
