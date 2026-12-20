import DependentOverlaps.Reveal.Divergence
import DependentOverlaps.Reveal.Thinning

/-!
Conditional one-site marginals and the probability that their product
belongs to the given section. The marginal in each factor is conditioned
only on the revealed coordinates.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

variable {ι α : Type*} [DecidableEq α]

def slice (p : (ι → α) → ℝ) (s : Finset (ι → α))
    (t : Finset ι) (x : ι → α) (i : ι) (b : α) : ℝ :=
  ∑ y ∈ fiber s t x with y i = b, p y

/-- A lower bound in each conditional law given all other coordinates.
The condition is imposed only on the support, in cross-multiplied form. -/
def Minorizes (p : (ι → α) → ℝ) (s : Finset (ι → α)) (q : α → ℝ) (δ : ℝ) : Prop :=
  ∀ i x, x ∈ s → ∀ b, δ * q b * mass p s {i} x ≤ slice p s {i} x i b

theorem Minorizes.partial {p : (ι → α) → ℝ} {s : Finset (ι → α)} {q : α → ℝ}
    {δ : ℝ} (h : Minorizes p s q δ) (hp : ∀ x ∈ s, 0 < p x)
    {t : Finset ι} {i : ι} (hi : i ∈ t) (x : ι → α) (b : α) :
    δ * q b * mass p s t x ≤ slice p s t x i b := by
  let f (y : ι → α) := if y i = b then p y else 0
  have he (u : Finset ι) (y : ι → α) : slice p s u y i b = mass f s u y := by
    rw [slice, sum_filter]
    rfl
  rw [he]
  refine mass_mono_condition hp f (singleton_subset_iff.mpr hi) ?_ x
  intro y hy
  rw [← he]
  exact h i y hy b

namespace Comparison

variable (c : Comparison ι α)

def row (t : Finset ι) (x : ι → α) (i : ι) (b : α) : ℝ :=
  slice c.p c.s t x i b / mass c.p c.s t x

theorem row_total [Fintype α] (t : Finset ι) {x : ι → α} (hx : x ∈ c.s) (i : ι) :
    ∑ b, c.row t x i b = 1 := by
  simp only [row, div_eq_mul_inv, ← sum_mul, slice]
  rw [sum_fiberwise (fiber c.s t x) (fun y => y i) c.p]
  exact mul_inv_cancel₀ (mass_pos c.hp t hx).ne'

variable [DecidableEq ι]

theorem row_at {t : Finset ι} {x y : ι → α} {i : ι} (hi : i ∈ t) (h : Agrees t y x) :
    c.row t x i (y i) = mass c.p c.s (t.erase i) y / mass c.p c.s t y := by
  rw [row, slice, fiber_eq c.s h.symm, fiber_erase c.s y hi, mass_eq c.p c.s h.symm]
  rfl

def product (t : Finset ι) (y : ι → α) : ℝ :=
  ∏ i ∈ t, mass c.p c.s (t.erase i) y / mass c.p c.s t y

omit [DecidableEq α] in
theorem product_pos (t : Finset ι) {y : ι → α} (hy : y ∈ c.e) : 0 < c.product t y := by
  exact prod_pos fun i _ =>
    div_pos (mass_pos c.hp (t.erase i) (c.sub hy)) (mass_pos c.hp t (c.sub hy))

theorem product_section [Fintype α] {q : α → ℝ} {δ r : ℝ}
    (h : Minorizes c.p c.s q δ) (hq : ∑ b, q b = 1) (hd : 0 ≤ δ)
    (hs : ∀ t x, (∑ y ∈ fiber c.e t x, ∏ i ∈ t, q (y i)) ≤ r ^ t.card)
    (t : Finset ι) {x : ι → α} (hx : x ∈ c.e) :
    mass (c.product t) c.e t x ≤ (1-δ+δ*r) ^ t.card := by
  have hr (i) (hi : i ∈ t) (b) : δ * q b ≤ c.row t x i b :=
    (le_div_iff₀ (mass_pos c.hp t (c.sub hx))).mpr (h.partial c.hp hi x b)
  have hthin := thin_product hq hd hs t x (fun i _ => c.row_total t (c.sub hx) i) hr
  refine le_trans (le_of_eq ?_) hthin
  refine sum_congr rfl fun y hy => prod_congr rfl fun i hi => ?_
  exact (c.row_at hi (mem_fiber.mp hy).2).symm

end Comparison
end DependentOverlaps.Reveal
