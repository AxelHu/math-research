import CutOverlaps.HistoryVarCost
import CutOverlaps.HistoryVarPrice

/-! Padding costs an arbitrarily small fraction of the Lyapunov
clock in the iterated limit. An exceptional replacement has the same
length as an unmodified word and therefore also costs little on average. -/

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
variable {p : Law A} {r : Schedule A} {x : Index} {k : ℕ} {ε t : ℝ}

open Guard

omit [MeasurableSingletonClass A] [MeasurableSpace A] [Nonempty A] in
theorem Schedule.light (r : Schedule A) (q : Frame A) (pos : 0 < ε) :
    ∀ᶠ x in late, fee q (r.shield x) ≤ ε * r.n x.2 := by
  let a := ε * Real.log 2 / 2
  have ha : 0 < a := half_pos (mul_pos pos log_two_pos)
  apply eventually_curry_iff.mpr
  filter_upwards [self_mem_nhdsWithin,
    (r.bias_small q physical).eventually (le_mem_nhds (neg_neg_of_pos ha))] with t ht h
  filter_upwards [r.pad_close q physical ht a ha] with i close
  have l := (abs_le.mp close).1
  have m := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (r.n i))
  change -Real.log (physical (lin q (r.pad t i))) / Real.log 2 ≤ ε * r.n i
  rw [div_le_iff₀ log_two_pos]
  dsimp only [a] at l m
  linarith only [l,m]

namespace TypicalSource

variable (s : TypicalSource p)

theorem raw_mean (real : q.real) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, (∫ w, fee q (s.word i w) ∂s.law i) ≤
      (p.chi q.factor + ε) * s.r.n i := by
  obtain ⟨C,bound⟩ := fee_count q
  have small : Tendsto (fun i => (s.law i).real (s.bad i) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using s.small.mul_const C
  filter_upwards [small.eventually (ge_mem_nhds pos)] with i hi
  let D := (s.bad i).indicator (fun _ => C * s.r.n i)
  have point (w : s.alpha i) : fee q (s.word i w) ≤ fee q (List.ofFn w) + D w := by
    by_cases h : w ∈ s.bad i
    · rw [show D w = _ from Set.indicator_of_mem h _]
      have le := bound (s.word i w)
      rw [s.r.len i _ (s.admitted i w)] at le
      exact le.trans (le_add_of_nonneg_left (fee_nn q _))
    simp [D,h,word]
  have cost := integral_mono (μ := s.law i) Integrable.of_finite Integrable.of_finite point
  rw [integral_add Integrable.of_finite Integrable.of_finite,window_mean p real] at cost
  have eq : (∫ w, D w ∂s.law i) = (s.law i).real (s.bad i) * C * s.r.n i := by
    unfold D
    rw [integral_indicator (Set.toFinite _).measurableSet,setIntegral_const,smul_eq_mul,mul_assoc]
  rw [eq] at cost
  rw [add_mul]
  exact cost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)))

theorem clock (real : q.real) (pos : 0 < ε) :
    ∀ᶠ x in late, (iid (s.law x.2)).chi (s.packet q x).factor ≤
      (p.chi q.factor + ε) * s.r.n x.2 := by
  let a := ε / 3
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [s.r.light q ha,later (s.raw_mean real ha)] with x pad mean
  rw [iid_chi]
  have e (w : s.alpha x.2) : bits |(s.packet q x).factor w| =
      fee q (s.word x.2 w) + 2 * fee q (s.r.shield x) := by
    rw [(s.packet q x).norm_factor (frame_real _ real)]
    change fee q (s.r.wrap x (s.word x.2 w)) = _
    rw [Schedule.wrap,fee_add,fee_add]
    ring
  simp_rw [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul]
  dsimp only [a] at pad mean
  linarith only [pad,mean]

end TypicalSource

end CutOverlaps.History.Sets.Variation
