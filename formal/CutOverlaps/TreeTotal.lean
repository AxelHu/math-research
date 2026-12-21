import CutOverlaps.TotalLoss
import CutOverlaps.Strict
import CutOverlaps.Budget

/-! The complete discarded-word term for a finite set of strict
refinements. Both finite-word masses and local surprises are taken
under the actual stationary law. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {B : ℕ → Type*}

def allowance (m n : ℕ) (a g : ℝ) :=
  limitBits m n * ((4*a + g) + 7/3 * (1/4:ℝ)^n) +
    2 * (2 / Real.log 2 * (1/2:ℝ)^n)

theorem tree_total (p : Process A) (hp : p.Positive) {n s : ℕ}
    (q : Tower A n B) (t : Finset ℕ) (strict : ∀ i ∈ t, q.splits i)
    {U W G : Set (Path A)} {a : ℝ} (ha : 0 < a)
    (hU : MeasurableSet U) (hW : MeasurableSet W) (hG : MeasurableSet G)
    (smallU : p.law.real U ≤ a^2) (smallW : p.law.real W ≤ a^2)
    {N : ℕ → ℕ} (scale : ∀ i ∈ t, n+i ≤ N i)
    (r : ℕ → Level A) (len : ∀ i ∈ t, spanLength n s (r i).k ≤ N i)
    (cover : ∀ i ∈ t, (r i).covered n s U W)
    (rare : ∀ i ∈ t, (r i).rare ⊆
      light p (spanLength n s (r i).k) (wordFloor (Fintype.card A) (N i)))
    (amb : ∀ i ∈ t, ∀ j < (r i).k,
      p.law.real ((r i).ambiguous j ∩ (shift ((j:ℤ)*s) ⁻¹' G)) ≤
        ambiguityBudget (Fintype.card A) n) :
    (∑ i ∈ t, (r i).loss p s (q.increment p i)) ≤
      allowance (Fintype.card A) n a (p.law.real Gᶜ) := by
  let d := fun i => budget (Fintype.card A) n (N i)
  have e : ∀ i ∈ t, (r i).small p s G (d i) :=
    fun i hi => (r i).budget_bound p (len i hi) (rare i hi) (amb i hi)
  have m : 0 < Fintype.card A := Fintype.card_pos
  have L := limit_nonneg m n
  have h := total_loss p (u := q.increment p) ha L hU hW hG smallU smallW cover
    (fun i _ => budget_nonneg _ _ (N i)) e (spill_integrable p n _)
    (fun i _ => q.increment_integrable p i)
    (fun x i _ => q.increment_nonneg p i x) (q.total p hp t)
  have sum := sum_budget m t (q.strict_count t strict) scale
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl sum) L)
    (mul_le_mul_of_nonneg_left (tail_decay p n) (by norm_num)))

end CutOverlaps
