import DependentOverlaps.Reveal.Local

/-!
The random-reveal bound for a finite event and an arbitrary finite law
on its support. Logarithms are natural in this file.
-/

noncomputable section
namespace DependentOverlaps.Reveal

open Finset
variable {ι α : Type*} {s e : Finset (ι → α)} {p : (ι → α) → ℝ}

/-- Condition a finite law on a positive-probability event. -/
def conditioned (hp : ∀ x ∈ s, 0 < p x) (h1 : ∑ x ∈ s, p x = 1)
    (he : e ⊆ s) (hE : 0 < ∑ x ∈ e, p x) : Comparison ι α where
  s := s
  e := e
  sub := he
  p := p
  q := fun x => p x / ∑ y ∈ e, p y
  hp := hp
  hq := fun x hx => div_pos (hp x (he hx)) hE
  hp1 := h1
  hq1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hE.ne'

theorem conditioned_cost (hp : ∀ x ∈ s, 0 < p x) (h1 : ∑ x ∈ s, p x = 1)
    (he : e ⊆ s) (hE : 0 < ∑ x ∈ e, p x) :
    (conditioned hp h1 he hE).kl ∅ = -Real.log (∑ x ∈ e, p x) := by
  let c := conditioned hp h1 he hE
  calc
    _ = ∑ x ∈ c.e, c.q x * (-Real.log (∑ y ∈ e, p y)) := by
      change c.kl ∅ = _
      refine sum_congr rfl fun x hx => ?_
      change c.q x * Real.log (mass c.q c.e ∅ x / mass c.p c.s ∅ x) = _
      rw [mass_empty _ hx, mass_empty _ (c.sub hx)]
      have hh := (hp x (he hx)).ne'
      change c.q x * Real.log (p x / (∑ y ∈ e, p y) / p x) = _
      rw [Real.log_div (div_ne_zero hh hE.ne') hh, Real.log_div hh hE.ne']
      ring
    _ = _ := by rw [← sum_mul, c.hq1, one_mul]

def rate (δ r : ℝ) := -Real.log (1-δ+δ*r)

theorem mixture_bounds {δ r : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : 0 < r) (hr' : r < 1) : 0 < 1-δ+δ*r ∧ 1-δ+δ*r < 1 := by
  exact ⟨add_pos_of_nonneg_of_pos (sub_nonneg.mpr hd') (mul_pos hd hr),
    by linarith only [mul_lt_mul_of_pos_left hr' hd]⟩

theorem rate_pos {δ r : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : 0 < r) (hr' : r < 1) : 0 < rate δ r := by
  obtain ⟨h,h'⟩ := mixture_bounds hd hd' hr hr'
  exact neg_pos.mpr (Real.log_neg h h')

variable [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α]

/-- The argument s is the support of the ambient law and e is the event
intersected with that support. A law with zero entries is allowed. -/
theorem random_reveal {q : α → ℝ} {δ r : ℝ} {L : ℕ}
    (hp : ∀ x ∈ s, 0 < p x) (h1 : ∑ x ∈ s, p x = 1) (he : e ⊆ s)
    (hq : ∑ b, q b = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r) (hr' : r < 1)
    (hminor : Minorizes p s q δ)
    (hs : ∀ t x, (∑ y ∈ fiber e t x, ∏ i ∈ t, q (y i)) ≤ r ^ t.card)
    (hL : 2 * Real.log (Fintype.card α) + rate δ r ≤ (L : ℝ) * rate δ r) :
    (∑ x ∈ e, p x) ≤ Real.exp (-(rate δ r * Fintype.card ι / (2 : ℝ)^(L+1))) := by
  by_cases hE : 0 < ∑ x ∈ e, p x
  · obtain ⟨h,h'⟩ := mixture_bounds hd hd' hr hr'
    have hc := (conditioned hp h1 he hE).sections hminor hq hd.le h h' hs univ
    simpa only [card_univ, rate] using hc.exponential hL hE (conditioned_cost hp h1 he hE)
  exact (not_lt.mp hE).trans (Real.exp_pos _).le

end DependentOverlaps.Reveal
