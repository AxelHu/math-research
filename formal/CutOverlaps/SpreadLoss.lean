import CutOverlaps.SpreadFamily

/-! The sole remaining geometric estimate in this
construction is the entropy loss for independent sums.
The allowed support set is arbitrary. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Dyadic

variable {E L G : Type*} [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {a : G → Dyadic E L} {S : Set E}

def supported (S : Set E) (p : Law E) := ∀ i, p.value i ∈ S

structure Loss (a : G → Dyadic E L) (S : Set E) where
  C : ℕ → ℝ
  pos : ∀ m, 1 ≤ C m
  independent : ∀ m, 0 < m → ∀ p : Fin m → Law E, (∀ i, supported S (p i)) →
    ∑ i, (p i).information ≤ sumEntropy p + C m * (1 + collisions (dispersion a) p)

namespace Loss

variable (loss : Loss a S)

def gauge : Gauge E where
  valid := supported S
  d := dispersion a
  K := 1+2*width a
  large := le_add_of_nonneg_right (mul_nonneg (by norm_num) (width_nn a))
  nn := fun p _ => nn_dispersion a p
  height := fun p _ h =>
    (uniform a p h).trans (by linarith only [width_nn a])
  mass := by
    intro p _ T
    apply (budget a p T).trans
    have nn : 0 ≤ p.information := by
      rw [p.formula]
      exact sum_nonneg fun i _ => mul_nonneg (p.positive i).le
        (bits_nonneg (p.fiber_positive i).le ((Cell.live p id i).trans (Cell.unit p id _)))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) nn
  C := loss.C
  cost := loss.pos
  adding := loss.independent

def grids : Grids loss.gauge G L where
  closed := by
    intro p hp q below i
    obtain ⟨j,h⟩ := below i
    rw [h]
    exact hp j
  cell := fun h θ => (a θ).cell h.toNat
  factor := fun h _ => scale h
  nn := fun h _ => nonnegative_scale h
  formula := fun _ _ _ => rfl

end Loss
end CutOverlaps.Dictionary.Dyadic
