import CutOverlaps.HistoryTailEntropy
import CutOverlaps.PairQuotientSource

/-! The variational problem uses arbitrary invariant two-sided laws.
No assumption on cuts or on one-letter probabilities occurs here. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

structure Law (A : Type*) [MeasurableSpace A] where
  μ : Measure (Path A)
  [prob : IsProbabilityMeasure μ]
  stationary : MeasurePreserving (shift 1) μ μ

attribute [instance] Law.prob

namespace Law

variable (p : Law A)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem moves (j : ℕ) : MeasurePreserving (shift j) p.μ p.μ := by
  simpa only [shift_iterate,mul_one] using p.stationary.iterate j

def cost (f : A → X) (n : ℕ) := H p.μ (productLabel f n)

theorem subadd (f : A → X) : Subadditive (p.cost f) := by
  intro m n
  have h := Tail.pull (p.moves m) (productLabel f n)
  exact ((H_mono (μ := p.μ) (product_concat f m n)).trans
    (H_pair _ _)).trans_eq (congrArg (p.cost f m + ·) h)

def rate (f : A → X) := (p.subadd f).lim

theorem nonneg (f : A → X) (n : ℕ) : 0 ≤ p.cost f n :=
  entropy_nonneg _ MeasurableSet.univ _ _

theorem bounded (f : A → X) : BddBelow (range fun n : ℕ => p.cost f n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (p.nonneg f n) (Nat.cast_nonneg _)

theorem limit (f : A → X) : Tendsto (fun n : ℕ => p.cost f n / n) atTop (𝓝 (p.rate f)) :=
  (p.subadd f).tendsto_lim (p.bounded f)

theorem rate_le (f : A → X) (hn : 0 < n) : p.rate f ≤ p.cost f n / n :=
  (p.subadd f).lim_le_div (p.bounded f) hn.ne'

theorem rate_nn (f : A → X) : 0 ≤ p.rate f :=
  ge_of_tendsto' (p.limit f) (fun n => div_nonneg (p.nonneg f n) (Nat.cast_nonneg _))

def source (p : Process A) : Law A :=
  ⟨p.law,measurable_shift 1,p.stationary 1⟩

theorem rate_source (p : Process A) (f : A → X) : (source p).rate f = rateOf f p := by
  have eq : blank (Path A) = trivialCells A := Cells.ext fun _ => blank_at _
  apply tendsto_nhds_unique ((source p).limit f)
  simp only [cost,H,eq,source]
  exact rate_limit f p

def chi (a : A → ℝ) := ∫ w, CutOverlaps.bits |a (w 0)| ∂p.μ

def score (a : A → ℝ) (b : A → ℂ) (V : Submodule ℝ ℂ) :=
  (finrank ℝ V : ℝ) + p.rate (onQuotient a b V) / p.chi a

end Law

end CutOverlaps.History.Sets.Variation
