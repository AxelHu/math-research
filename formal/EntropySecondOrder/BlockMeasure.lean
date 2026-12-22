import EntropySecondOrder.BlockCost

/-!
# Time measurability of integrated test costs

All projection sums are finite. For the noise integrals we only use joint
measurability and do not need estimates uniform over all signal positions.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open EntropyIncrements

open EntropyIncrements.Gauss.Correlated

theorem measurable_norm2 {g : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    Measurable (fun t => norm2 (g t)) := by
  have h : StronglyMeasurable (Function.uncurry (fun t x => (g t x)^2)) :=
    (hg.pow 2).stronglyMeasurable
  exact (h.integral_prod_right (ν := std)).measurable

namespace Block
variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}
  (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
  (X : ∀ i, Ω i → ℝ) (A : Finset I)

include hw hs

theorem cost_measurable (s : ℝ) : Measurable (cost w X A s) := by
  let W := Gauss.weight w
  let Y := blockSum X univ
  let g := sample W Y
  let a := fun t => avg W (g t)
  let b := fun t => project w A (g t)
  have hw' := weight_pos hw
  have hs' := weight_sum hs
  have hm := (fisher_continuous W Y hw' hs').measurable
  have h (i) : Continuous (fun p : ℝ × ℝ => g p.1 i p.2) := by
    have hh := (score_joint_continuous W Y hw' hs').comp
      (show Continuous (fun p : ℝ × ℝ => (p.1,p.2 + exp p.1*Y i)) by fun_prop)
    exact hh
  have ha : Continuous (fun p : ℝ × ℝ => a p.1 p.2) :=
    continuous_finset_sum univ fun i _ => (h i).const_mul (W i)
  have hb (i) : Continuous (fun p : ℝ × ℝ => b p.1 i p.2) :=
    continuous_finset_sum univ fun j _ => (h (A.piecewise i j)).const_mul (W j)
  have he : Measurable (remainder W Y) := by
    rw [show remainder W Y = fun t => norm2 (a t) - fisher W Y t ^ 2 from
      funext (remainder_eval hw' hs' Y)]
    exact (measurable_norm2 (g := a) ha).sub (hm.pow_const 2)
  have hq : Measurable (fun t => projectedVar w A (g t)) := by
    have hz (i) : Measurable (fun t => norm2 (centered W (b t) i)) := by
      apply measurable_norm2
      exact (hb i).sub (continuous_finset_sum univ fun j _ => (hb j).const_mul (W j))
    exact Finset.measurable_fun_sum univ fun i _ => (hz i).const_mul (W i)
  exact ((((measurable_const (a := (1:ℝ))).sub hm).pow_const 2).add he).add
    (hq.const_mul (exp (2*s)))

end Block
end EntropySecondOrder
