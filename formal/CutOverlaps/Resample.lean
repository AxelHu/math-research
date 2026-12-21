import CutOverlaps.Marked
import CutOverlaps.Refund

/-!
# Resampling after revealing a finite context

The event can depend on the context. The marked sites may be chosen
after seeing it. The retained set is shared by all tests.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

lemma decay {c θ : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ θ)
    (hu : θ ≤ Real.exp (-(4*c))) {n k : ℕ} (hn : n ≤ 2 * k) :
    Real.exp (n*c) * θ^k ≤ Real.exp (-(n*c)) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu k) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
  have hn' : (n:ℝ) ≤ 2*k := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hn' hc]

variable {Ω α : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    {X : ℕ → Ω → α} {F : ℕ → Ω → ℝ}
    [Fintype α] [DecidableEq α]

lemma Record.context (h : Record m X F m₀)
    {D G : Set Ω} (hd : MeasurableSet[m 0] D)
    {n : ℕ} {p : ℕ → α → ℝ} (hn : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i : Fin n, ∑ a, p i a = 1)
    (hp : ∀ i, i < n → ∀ a, ∀ᵐ x ∂μ, x ∈ D →
      μ[({z | X i z = a} : Set Ω).indicator (fun _ => (1:ℝ)) | m i] x ≤
        Real.exp (F i x) * p i a)
    {E : Finset (Fin n → α)}
    {q : α → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    {c r δ : ℝ} (hc : 0 ≤ c) (hd0 : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hu : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {marked : Finset (Fin n)} (test : Tested E marked q r)
    (many : 3*n ≤ 4*marked.card)
    {good : Finset (Fin n)} (num : 3*n ≤ 4*good.card)
    (low : ∀ i ∈ good, ∀ a, δ*q a ≤ p i a)
    (hg : ∀ x ∈ G, (∑ i ∈ range n, F i x) ≤ n*c) :
    μ.real ((D ∩ {x | (fun i : Fin n => X i x) ∈ E}) ∩ G) ≤
      μ.real D * Real.exp (-(n*c)) := by
  refine (h.retained hd hn hp E hg).trans ?_
  have bound := test.resample hq h1 (p := fun i : Fin n => p i) (fun i => hn i) (fun i => hs i)
    hd0 good low
  have k := many_retained good marked (by simpa using num) (by simpa using many)
  rw [Fintype.card_fin] at k
  rw [mul_comm (Real.exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans
      (decay hc ht hu k)) measureReal_nonneg

end CutOverlaps
