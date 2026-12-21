import CutOverlaps.BinaryRecovery

/-! Exact recovery from a coarsening and the coded point gives
a lower bound for the increase of mutual information, including
the full past spelling as side information. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.PairReader
open Cells Components Observation Phase

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {P R Q : Cells (Path A)}
    (p : Process A)

omit [MeasurableSpace X] in
theorem determined (refines : P.refines R) : entropy p.law univ R P = 0 := by
  have eq : P.pair R = P := Cells.ext fun x => inter_eq_left.mpr (refines x)
  simp only [entropy,score,eq,sub_self,integral_zero]

omit [MeasurableSpace X] in
theorem diff (refines : P.refines R) :
    entropyOf p P = entropyOf p R + entropy p.law univ P R := by
  have e := swap_cost p P R
  rwa [determined p refines,add_zero] at e

theorem saved (Z : Observation (Path A) X) (h : P.refines R) (g : R.refines Q)
    (recover : ∃ C : Cells X, (R.pair (Z.read C)).refines P) :
    Z.cost p.law P Q ≤ entropy p.law univ R Q := by
  obtain ⟨C,sufficesC⟩ := recover
  have no := Z.cost_le p.law P R C
  rw [determined p sufficesC] at no
  rw [Z.chain p h g]
  refine (add_le_of_nonpos_right no).trans ?_
  exact (Z.cost_le p.law R Q (blank X)).trans
    (entropy_mono p.law MeasurableSet.univ R (fst Q _))

variable {K : Type*} [MetricSpace X] [CompactSpace X] [BorelSpace X]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    {a : ℕ} {u v : Word A a}

theorem increase (inj : ∀ i, Function.Injective (f i).map)
    (apart : Disjoint (range (point f a u).map) (range (point f a v).map)) (b : ℕ) :
    (s.observed meas).pointInfo p b + entropy p.law univ (words A (b+a)) (label u v b) ≤
      (s.observed meas).pointInfo p (b+a) := by
  have h := forget u v b
  have g := keeps u v b
  have cut := saved p ((s.observed meas).moved b) h g (undo s meas apart b)
  unfold pointInfo
  rw [diff p h,diff p g,(s.observed meas).decompose p (h.trans g),
    s.first_word meas inj p _ b]
  linarith only [cut]

end CutOverlaps.PairReader
