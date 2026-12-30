module

public import PriceCost.Ticket

/-!
# Exact lower bounds for finite conversion costs

A cover by unit expansions gives finite upper bounds. A single slice
gives strictly positive lower bounds. Once a logarithmic function is
identified by these infima, the conversion laws follow by the order
properties of greatest lower bounds, without assuming attainment.
-/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real

variable {T : Type*} [CommMonoid T]

/-- Logarithm of the least linear budget in the sense of an infimum. -/
def singleCost (S : Model T) (x y : T) : ℝ :=
  log (sInf {a : ℝ | Ticket S x y a})

variable {S : Model T} {f : T → ℝ} {x y : T}

/-- A unit expansion is required only at the target. -/
theorem UnitExpansion.singleCost_isGLB (hy : UnitExpansion S y)
    (hs : ∃ g, Slice S g) (x : T) :
    IsGLB {r : ℝ | Ticket S x y r} (exp (singleCost S x y)) := by
  obtain ⟨g,hg⟩ := hs
  have hne : {r : ℝ | Ticket S x y r}.Nonempty := hy.ticket x
  have hl : exp (g y - g x) ∈ lowerBounds {r : ℝ | Ticket S x y r} :=
    fun _ ht => Ticket.test ht hg
  have hb := isGLB_csInf hne ⟨_,hl⟩
  rw [singleCost,exp_log ((exp_pos _).trans_le (hb.2 hl))]
  exact hb

theorem singleCost_isGLB (hu : ∀ x, UnitExpansion S x) (hs : ∃ g, Slice S g) (x y : T) :
    IsGLB {r : ℝ | Ticket S x y r} (exp (singleCost S x y)) :=
  (hu y).singleCost_isGLB hs x

theorem Slice.le_singleCost (hf : Slice S f) (hu : ∀ x, UnitExpansion S x) (x y : T) :
    f y - f x ≤ singleCost S x y :=
  exp_le_exp.mp ((singleCost_isGLB hu ⟨f,hf⟩ x y).2 (fun _ ht => Ticket.test ht hf))

/-- Arbitrarily small positive logarithmic slack suffices for a finite ticket. -/
theorem singleCost_approx (hu : ∀ x, UnitExpansion S x) (hs : ∃ g, Slice S g)
    (x y : T) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, Ticket S x y r ∧ exp (singleCost S x y) ≤ r ∧
      r < exp (singleCost S x y + ε) :=
  (singleCost_isGLB hu hs x y).exists_between (exp_lt_exp.mpr (lt_add_of_pos_right _ hε))

namespace Ticket

variable {c : T → T → ℝ}
    (hc : ∀ x y, IsGLB {r : ℝ | Ticket S x y r} (exp (c x y)))

include hc

/-- The infimum of a product of two independent positive budgets. -/
theorem le_mul_inf {u v : T} {r : ℝ}
    (h : ∀ a b, Ticket S x y a → Ticket S u v b → r ≤ a * b) :
    r ≤ exp (c x y) * exp (c u v) := by
  rw [← div_le_iff₀ (exp_pos _)]
  apply (hc x y).2
  intro a ha
  have hp := Ticket.pos ha
  rw [div_le_iff₀ (exp_pos _),mul_comm a,← div_le_iff₀ hp]
  apply (hc u v).2
  intro b hb
  rw [div_le_iff₀ hp,mul_comm b]
  exact h a b ha hb

theorem serial_inf (x y z : T) : c x z ≤ c x y + c y z := by
  rw [← exp_le_exp,exp_add]
  exact le_mul_inf hc fun _ _ hx hy => (hc x z).1 (hx.serial hy)

theorem parallel_inf (x y u v : T) : c (x * u) (y * v) ≤ c x y + c u v := by
  rw [← exp_le_exp,exp_add]
  exact le_mul_inf hc fun _ _ hx hu => (hc _ _).1 (hx.parallel hu)

theorem mono_inf (a : T) (he : S.step x y) : c a y ≤ c a x :=
  exp_le_exp.mp ((hc a x).2 (fun _ ht => (hc a y).1 (Ticket.step he ht)))

theorem scale_inf (r : ℝ) (a x : T) : c a (S.scale r x) = r + c a x := by
  apply exp_injective
  rw [exp_add]
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ (exp_pos _)]
    apply (hc a x).2
    intro b hb
    rw [div_le_iff₀ (exp_pos _),mul_comm b]
    exact (hc _ _).1 (Ticket.scale r hb)
  apply (hc a (S.scale r x)).2
  intro b hb
  have he := (hc a x).1 (Ticket.unscale r hb)
  rwa [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm _ (exp r)] at he

theorem sum_inf (a : T) {z : T} (he : S.sum x y z) :
    exp (c a z) ≤ exp (c a x) + exp (c a y) := by
  rw [← sub_le_iff_le_add]
  apply (hc a x).2
  intro b hb
  rw [sub_le_iff_le_add,add_comm b,← sub_le_iff_le_add]
  apply (hc a y).2
  intro d hd
  rw [sub_le_iff_le_add,add_comm d]
  exact (hc _ _).1 (Ticket.sum he hb hd)

/-- The identity has cost at most one. Serial composition forces
the reverse inequality for any strictly positive infimum. -/
theorem cost_of_isGLB : Cost S c where
  self x := by
    apply le_antisymm (exp_le_one_iff.mp ((hc x x).1 Ticket.id))
    linarith only [serial_inf hc x x x]
  serial := serial_inf hc
  parallel := parallel_inf hc
  mono a _ _ he := mono_inf hc a he
  scale := scale_inf hc
  tri a _ _ _ he := sum_inf hc a he

end Ticket

end PhasePrices
