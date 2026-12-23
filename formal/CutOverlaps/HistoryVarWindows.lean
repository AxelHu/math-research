import CutOverlaps.HistoryVarFinite
import CutOverlaps.IidSpelling

/-! Continuous finite-window costs under Bernoulli interpolation,
including the two endpoints where some letters disappear. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary

namespace Law
variable (p : Law A)

def window (n : ℕ) : Measure (Word A n) := p.μ.map (block 0 n)

instance window_prob (n : ℕ) : IsProbabilityMeasure (p.window n) :=
  Measure.isProbabilityMeasure_map (measurable_block 0 n).aemeasurable

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem window_map (n : ℕ) : MeasurePreserving (block 0 n) p.μ (p.window n) :=
  ⟨measurable_block _ _,rfl⟩

theorem window_cost (f : A → X) (n : ℕ) :
    p.cost f n = Dictionary.price (p.window n) (fun w => multiply f n (extend w)) := by
  let g (w : Word A n) := multiply f n (extend w)
  have h : productLabel f n = (label g).read (measurable_block 0 n) :=
    Cells.ext fun _ => rfl
  rw [cost,h]
  exact Tail.pull (p.window_map n) (label g)

end Law

abbrev iid (ν : Measure A) [IsProbabilityMeasure ν] := Law.source (Line.bernoulli ν)

omit [Nonempty A] in
theorem window_weight (ν : Measure A) [IsProbabilityMeasure ν] (w : Word A n) :
    ((iid ν).window n).real {w} = ∏ i, ν.real {w i} := by
  rw [Law.window,measureReal_def,Measure.map_apply (measurable_block _ _)
    (measurableSet_singleton w)]
  exact Line.Iid.probability ν w

omit [Nonempty A] in
theorem iid_chi (ν : Measure A) [IsProbabilityMeasure ν] (a : A → ℝ) :
    (iid ν).chi a = ∫ i, bits |a i| ∂ν := by
  have h : MeasurePreserving (fun w : Path A => w 0) (iid ν).μ ν :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (fun _ : ℤ => ν) _⟩
  exact Kernel.transfer h (fun i => bits |a i|)

variable {T : Type*} [TopologicalSpace T] (ν : T → Measure A)
    [prob : ∀ t, IsProbabilityMeasure (ν t)] (atoms : ∀ i, Continuous fun t => (ν t).real {i})

include atoms

theorem continuous_window (f : A → X) (n : ℕ) :
    Continuous fun t => (iid (ν t)).cost f n := by
  simp_rw [Law.window_cost]
  refine continuous_price _ (fun w => ?_) _
  simp_rw [window_weight]
  exact continuous_finset_prod _ fun i _ => atoms (w i)

omit [Nonempty A] in
theorem continuous_clock (a : A → ℝ) : Continuous fun t => (iid (ν t)).chi a := by
  simp_rw [iid_chi,integral_fintype Integrable.of_finite,smul_eq_mul]
  exact continuous_finset_sum _ fun i _ => (atoms i).mul continuous_const

end CutOverlaps.History.Sets.Variation
