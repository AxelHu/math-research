import BoundedRemainder.Profiles

/-! Change in the conditional entropy of each digit residue under a
stationary affine carry. The refinement need not recover the old
suffix from the new one. -/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

def digitProfile (s : Finset Ω) (w : Ω → ℝ) (R : Ω → ℕ) (p p₀ n : ℕ) :=
  profile s w (fun x => digit p n (R x) % p₀) (tailWord p n ∘ R)

theorem residue_moment (hw : ∀ x ∈ s, 0 < w x) {p p₀ m a n : ℕ} (hp : 0 < p)
    (hp₀ : 0 < p₀) (hn : n < m) (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    {R R' : Ω → ℕ} (Z : Ω → ℕ)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m]) (hstat : SameLaw s w R R') :
    ∑ x ∈ s, w x * (digitProfile s w R p p₀ n x - digitProfile s w R' p p₀ n x)^2 ≤
      16 * p₀ * newLoss s w R R' Z p p₀ n := by
  let b := tailWord p n ∘ R
  let b' := tailWord p n ∘ R'
  let f := fun x => digit p n (R x) % p₀
  let f' := fun x => digit p n (R' x) % p₀
  let A := join b Z
  have hf : ∀ x ∈ s, f x ∈ range p₀ := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp₀)
  have hf' : ∀ x ∈ s, f' x ∈ range p₀ := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp₀)
  have href : ∀ x ∈ s, ∀ y ∈ s, A x = A y → b' x = b' y := by
    intro x hx y hy he
    have he' : tailWord p n (R x) = tailWord p n (R y) := (Prod.mk.inj he).1
    unfold b'
    simp only [Function.comp_apply, new_tail hn.le (h x hx), new_tail hn.le (h y hy),
      he', (Prod.mk.inj he).2]
  have he : ∀ x, profile s w f A x = profile s w f' A x := by
    intro x
    apply congrArg (· / mass (cell s A (A x)) w)
    apply entropy_congr
    intro y hy z hz
    have h₁ := (new_digit hp hn (h y (cell_sub _ _ _ hy))).of_dvd hd
    have h₂ := (new_digit hp hn (h z (cell_sub _ _ _ hz))).of_dvd hd
    have eq : A y = A z := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    have eq' : tailWord p n (R y) = tailWord p n (R z) := (Prod.mk.inj eq).1
    rw [eq', (Prod.mk.inj eq).2] at h₁
    exact carry_iff hc h₁ h₂
  have h₁ := profile_moment hw hf b A (fun _ _ _ _ e => (Prod.mk.inj e).1)
  have h₂ := profile_moment hw hf' b' A href
  rw [card_range] at h₁ h₂
  have hbefore : cond s w f b = cond s w f' b' :=
    hstat.conditioned (fun r => digit p n r % p₀) (tailWord p n)
  have hafter : cond s w f A = cond s w f' A :=
    congrArg (· - entropy s w A) (refined_entropy hp hn hd hc R R' Z h w)
  rw [hbefore, hafter] at h₁
  have hpt (x) (hx : x ∈ s) :
      w x * (digitProfile s w R p p₀ n x - digitProfile s w R' p p₀ n x)^2 ≤
      2 * (w x * (profile s w f b x - profile s w f A x)^2) +
      2 * (w x * (profile s w f' b' x - profile s w f' A x)^2) := by
    change w x * (profile s w f b x - profile s w f' b' x)^2 ≤ _
    rw [he x]
    linarith [mul_nonneg (hw x hx).le (sq_nonneg
      (profile s w f b x + profile s w f' b' x - 2 * profile s w f' A x))]
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  change _ ≤ 16 * p₀ * (cond s w f' b' - cond s w f' A)
  linarith

/-- Unnormalized digit entropies in nats. Divide by log p₀ squared
for the normalized profiles in the article. -/
theorem transport_moment (hw : ∀ x ∈ s, 0 < w x) {p p₀ m a : ℕ} (hp : 0 < p)
    (hp₀ : 0 < p₀) (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < p^m)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m])
    (hstat : SameLaw s w R R') :
    ∑ n ∈ range m, ∑ x ∈ s,
      w x * (digitProfile s w R p p₀ n x - digitProfile s w R' p p₀ n x)^2 ≤
      16 * p₀ * info s w R Z := by
  have hsum := (digit_transport hw hp hd hc Z hr h hstat).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun n hn =>
    residue_moment hw hp hp₀ (mem_range.mp hn) hd hc Z h hstat

end BoundedRemainder
