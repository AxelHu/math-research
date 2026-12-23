import CutOverlaps.HistoryVarTypical

/-! The per-letter loss is small for every fixed quotient, even
after revealing an arbitrary message from the same alphabet. -/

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

theorem later {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) :
    ∀ᶠ x in late, P x.2 :=
  eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

namespace TypicalSource
variable (s : TypicalSource p)

theorem price_bound (real : q.real) (V : Submodule ℝ ℂ) (k : ℕ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ tag : s.alpha i → Message A (s.r.n i) k,
      (p.rate (onQuotient q.factor q.b V) - ε) * s.r.n i ≤
        entropy (s.law i) univ (label (view q V ∘ s.word i)) (label tag) := by
  let a := ε/3
  have ha : 0 < a := by unfold a; positivity
  let b := Real.log (Fintype.card A) / Real.log 2
  have small : Tendsto (fun i => (s.law i).real (s.bad i) * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using s.small.mul_const b
  filter_upwards [s.r.go.eventually (message_price A k ha),
    (s.r.top.const_mul_atTop ha).eventually (eventually_ge_atTop 1),
    small.eventually (ge_mem_nhds ha)] with i bill big few
  intro tag
  have count : H (s.law i) (label tag) ≤ a * s.r.n i := (Route.choices _ tag).trans bill
  have len : 1 ≤ a * s.r.n i := big
  have loss : (s.law i).real (s.bad i) * (b * s.r.n i) ≤ a * s.r.n i := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _)
  have le := (le_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (s.pos i))).mp
    (p.rate_le (onQuotient q.factor q.b V) (s.pos i))
  have z := s.exception i real V
  change _ ≤ H _ _ + 1 + (s.law i).real (s.bad i) * (b * s.r.n i) at z
  have e := Tail.expense (μ := s.law i) (label (view q V ∘ s.word i)) (label tag)
  have eq : ε = 3*a := by unfold a; ring
  linarith only [le,z,e,count,len,loss,congrArg (· * (s.r.n i:ℝ)) eq]

end TypicalSource

end CutOverlaps.History.Sets.Variation
