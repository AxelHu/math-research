import EntropySecondOrder.BlockTest

/-!
# Exact cost of the projected score

The uncentered score has coefficient M in the signed first mode.
The part of its mean beyond that mode contributes the common remainder.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open EntropyIncrements

open EntropyIncrements.Gauss.Correlated

def value (M η Q : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (1 - M t)^2 + η t + exp (2*s)*Q t

namespace Block
variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}
  (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
  (X : ∀ i, Ω i → ℝ) (A : Finset I)

def cost (w : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → ℝ) (A : Finset I) :=
  value (fisher (Gauss.weight w) (blockSum X univ))
    (remainder (Gauss.weight w) (blockSum X univ))
    (fun t => projectedVar w A (sample (Gauss.weight w) (blockSum X univ) t))

theorem cost_eq (s t : ℝ) :
    (signal hw hs X A).penalty s (family hw hs X A t) = cost w X A s t := by
  let S := signal hw hs X A
  let Y := blockSum X univ
  let G := sample (Gauss.weight w) Y t
  let D := project w A G
  have hG := sample_memLp _ Y (weight_pos hw) (weight_sum hs) t
  have hD := project_mem w A hG
  have hm : (signal hw hs X A).mean (family hw hs X A t) =
      (avg_mem (Gauss.weight w) hG).toLp _ := by
    refine (S.mean_toLp hD).trans ?_
    exact Lp.ext ((avg_mem _ hD).coeFn_toLp.trans
      ((EventuallyEq.of_eq (project_avg hs A G)).trans (avg_mem _ hG).coeFn_toLp.symm))
  have hcoef : (signal hw hs X A).coeff (family hw hs X A t) 1 =
      fisher (Gauss.weight w) Y t := by
    rw [Signal.coeff, mode_one, hm, inner_neg_left, first_toLp]
    change -mom (avg (Gauss.weight w) G) = _
    rw [sample_avg_mom (weight_pos hw) (weight_sum hs), neg_neg]
  have hv : projectedVar w A G = energy (Gauss.weight w) D - norm2 (avg (Gauss.weight w) G) := by
    rw [projectedVar, energy_centered (weight_sum hs) hD, project_avg hs]
  rw [Signal.penalty, hcoef, hm, inner_norm2]
  change 1 - 2 * fisher (Gauss.weight w) Y t + norm2 (avg (Gauss.weight w) G) +
    exp (2*s) * (S.pair (family hw hs X A t) (family hw hs X A t) -
      norm2 (avg (Gauss.weight w) G)) =
    (1 - fisher (Gauss.weight w) Y t)^2 + remainder (Gauss.weight w) Y t +
      exp (2*s)*projectedVar w A G
  have hp : S.pair (family hw hs X A t) (family hw hs X A t) =
      energy (Gauss.weight w) D := S.pair_toLp hD
  rw [hp, hv, remainder_eval (weight_pos hw) (weight_sum hs)]
  unfold G
  ring

end Block
end EntropySecondOrder
