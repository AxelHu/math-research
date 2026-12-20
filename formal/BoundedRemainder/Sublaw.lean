import BoundedRemainder.Restriction

/-!
Change of one fixed conditional profile under the multiplier.
The reference law is stationary. A sublaw needs only a one-sided
total variation bound, expressed against bounded tests.
-/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω : Type*} {s t : Finset Ω} {w : Ω → ℝ}

def wordProfile (s : Finset Ω) (w : Ω → ℝ) (R : Ω → ℕ) (p p₀ n r : ℕ) :=
  meanEnt (cell s (tailWord p n ∘ R) (tailWord p n r)) w
    (fun x => digit p n (R x) % p₀)

theorem profile_range (hw : ∀ x ∈ s, 0 < w x) {p₀ : ℕ} (hp₀ : 0 < p₀)
    (R : Ω → ℕ) (p n r : ℕ) :
    0 ≤ wordProfile s w R p p₀ n r ∧ wordProfile s w R p p₀ n r ≤ Real.log p₀ := by
  let t := cell s (tailWord p n ∘ R) (tailWord p n r)
  let f := fun x => digit p n (R x) % p₀
  have ht : ∀ x ∈ t, 0 < w x := fun x hx => hw x (cell_sub _ _ _ hx)
  change 0 ≤ entropy t w f / mass t w ∧ entropy t w f / mass t w ≤ Real.log p₀
  refine ⟨div_nonneg (entropy_nonneg ht f) (mass_nonneg ht), ?_⟩
  by_cases h : t.Nonempty
  · rw [div_le_iff₀ (mass_pos ht h), mul_comm]
    simpa only [card_range] using entropy_upper ht f (range p₀)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp₀)) ⟨0, mem_range.mpr hp₀⟩
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [mass, sum_empty, div_zero]
    exact Real.log_nonneg (by exact_mod_cast hp₀)

theorem SameLaw.word {R R' : Ω → ℕ} (h : SameLaw s w R R') (p p₀ n : ℕ) :
    wordProfile s w R p p₀ n = wordProfile s w R' p p₀ n := by
  funext r
  let B := tailWord p n
  let d := fun a => digit p n a % p₀
  let t := cell s (B ∘ R) (B r)
  let t' := cell s (B ∘ R') (B r)
  have htest (F : ℕ → ℝ) : ∑ x ∈ t, w x * F (R x) = ∑ x ∈ t', w x * F (R' x) := by
    simpa only [t, t', cell, sum_filter, Function.comp_apply, mul_ite, mul_zero] using
      h (fun a => if B a = B r then F a else 0)
  have hm : mass t w = mass t' w := by simpa only [mass, mul_one] using htest (fun _ => 1)
  have hc (j : ℕ) : mass (cell t (d ∘ R) j) w = mass (cell t' (d ∘ R') j) w := by
    simpa only [cell, mass, sum_filter, Function.comp_apply, mul_ite, mul_zero, mul_one] using
      htest (fun a => if d a = j then 1 else 0)
  change entropy t w (d ∘ R) / mass t w = entropy t' w (d ∘ R') / mass t' w
  rw [entropy, entropy, hm]
  simp_rw [hc]
  exact congrArg (· / mass t' w) (htest
    (fun a => Real.log (mass t' w) - Real.log (mass (cell t' (d ∘ R') (d a)) w)))

def ShiftCost (s : Finset Ω) (w : Ω → ℝ) (R R' : Ω → ℕ) (δ : ℝ) : Prop :=
  ∀ (A : ℝ) (g : ℕ → ℝ), (∀ r, 0 ≤ g r ∧ g r ≤ A) →
    (∑ x ∈ s, w x * g (R' x)) ≤ (∑ x ∈ s, w x * g (R x)) + A * δ

theorem profile_shift (hw : ∀ x ∈ s, 0 < w x) (ht : t ⊆ s) {p₀ : ℕ}
    (hp₀ : 0 < p₀) (p m : ℕ) {R R' : Ω → ℕ} {δ : ℝ}
    (hδ : ShiftCost t w R R' δ) :
    let g := fun n r => (wordProfile s w R p p₀ n r - wordProfile t w R p p₀ n r)^2
    (∑ n ∈ range m, ∑ x ∈ t, w x * g n (R' x)) ≤
      (∑ n ∈ range m, ∑ x ∈ t, w x * g n (R x)) + m * ((Real.log p₀)^2 * δ) := by
  let g := fun n r => (wordProfile s w R p p₀ n r - wordProfile t w R p p₀ n r)^2
  have hh (n r : ℕ) : 0 ≤ g n r ∧ g n r ≤ (Real.log p₀)^2 := by
    have h₁ := profile_range hw hp₀ R p n r
    have h₂ := profile_range (s := t) (fun x hx => hw x (ht hx)) hp₀ R p n r
    refine ⟨sq_nonneg _, ?_⟩
    unfold g
    rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (h₁.1.trans h₁.2), abs_le]
    constructor <;> linarith
  have hsum := sum_le_sum (s := range m) fun n _ => hδ _ (g n) (hh n)
  simpa only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] using hsum

/-- Use the same profile at both points, under the restricted sample.
The original and shifted restricted laws may differ. The last term
pays for this discrepancy, while the middle term pays for the event. -/
theorem word_transport (hw : ∀ x ∈ s, 0 < w x) {p p₀ m a : ℕ} (hp : 0 < p)
    (hp₀ : 0 < p₀) (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < p^m)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m])
    (hstat : SameLaw s w R R') (E : Ω → Bool)
    {δ : ℝ} (hδ : ShiftCost (cell s E true) w R R' δ) :
    let t := cell s E true
    let F := wordProfile t w R p p₀
    ∑ n ∈ range m, ∑ x ∈ t, w x * (F n (R x) - F n (R' x))^2 ≤
      48 * p₀ * info s w R Z + 24 * p₀ * mass s w * Real.log 2 +
      3 * m * (Real.log p₀)^2 * δ := by
  let t := cell s E true
  let F := wordProfile t w R p p₀
  let G := wordProfile s w R p p₀
  let J := fun n r => (G n r - F n r)^2
  have ht : t ⊆ s := cell_sub _ _ _
  have h₁ : (∑ n ∈ range m, ∑ x ∈ t, w x * J n (R x)) ≤
      4 * p₀ * (mass s w * Real.log 2) :=
    (restriction_moment hw hp₀ R hr E).trans (mul_le_mul_of_nonneg_left
      (binary_cost hw R E) (by positivity))
  have h₂ : (∑ n ∈ range m, ∑ x ∈ t, w x * J n (R' x)) ≤
      4 * p₀ * (mass s w * Real.log 2) + m * ((Real.log p₀)^2 * δ) :=
    (profile_shift hw ht hp₀ p m hδ).trans (add_le_add_left h₁ _)
  have h₃ : (∑ n ∈ range m, ∑ x ∈ t, w x * (G n (R x) - G n (R' x))^2) ≤
      16 * p₀ * info s w R Z := by
    refine le_trans ?_ (transport_moment hw hp hp₀ hd hc Z hr h hstat)
    refine sum_le_sum fun n _ => ?_
    change (∑ x ∈ t, w x * (G n (R x) - G n (R' x))^2) ≤
      ∑ x ∈ s, w x * (G n (R x) - wordProfile s w R' p p₀ n (R' x))^2
    rw [← hstat.word p p₀ n]
    exact sum_le_sum_of_subset_of_nonneg ht fun x hx _ =>
      mul_nonneg (hw x hx).le (sq_nonneg _)
  have hpt (n x) (hx : x ∈ t) :
      w x * (F n (R x) - F n (R' x))^2 ≤
        3 * (w x * J n (R x)) + 3 * (w x * J n (R' x)) +
        3 * (w x * (G n (R x) - G n (R' x))^2) := by
    have h₀ := (hw x (ht hx)).le
    let u := F n (R x) - G n (R x)
    let v := G n (R x) - G n (R' x)
    let z := G n (R' x) - F n (R' x)
    unfold J
    have hu := mul_nonneg h₀ (sq_nonneg (u-v))
    have hv := mul_nonneg h₀ (sq_nonneg (v-z))
    have hz := mul_nonneg h₀ (sq_nonneg (z-u))
    dsimp only [u, v, z] at hu hv hz
    linarith
  have hsum := sum_le_sum (s := range m) fun n _ => sum_le_sum (hpt n)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  exact hsum.trans (by linarith)

end BoundedRemainder
