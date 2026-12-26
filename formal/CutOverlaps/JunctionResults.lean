import CutOverlaps.JunctionCompatibility
import CutOverlaps.JunctionCritical
import CutOverlaps.JunctionExamples

/-! Integer bounds, ordinary quotients and the strict weak second moment criterion. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
variable {A E : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : SimInput A E} {p : Law A}

/-- Theorem 1.3.3, the integer bound and its consequences. -/
theorem SimInput.finite_states (full : Cost.Full p) (spans : Cost.Spans g)
    (fin : p.active.Finite) : Cost.Bounds p g.system :=
  Cost.bounds full spans fin (g.compatible p)

theorem SimInput.connected_states (full : Cost.Full p) (spans : Cost.Spans g)
    (fin : p.active.Finite) (connected : IsPreconnected (Cost.rotations g)) :
    Cost.Formula p g.system :=
  Cost.connected full spans fin connected (g.compatible p)

/-- Theorem 1.3.4, strict threshold. In the real-valued limsup formulation
eventual boundedness is explicit, excluding the value assigned to an unbounded supremum. -/
theorem SimInput.quarter (full : Cost.Full p) (spans : Cost.Spans g)
    (connected : IsPreconnected (Cost.rotations g))
    (bdd : IsBoundedUnder (· ≤ ·) atTop (Touch.stat p))
    (low : limsup (Touch.stat p) atTop < 1/4) : Cost.Formula p g.system :=
  Cost.quarter full spans connected (g.compatible p) bdd low

theorem SimInput.eventual_quarter (full : Cost.Full p) (spans : Cost.Spans g)
    (connected : IsPreconnected (Cost.rotations g)) {c : ℝ} (hc : c < 1/4)
    (low : ∀ᶠ t in atTop, Touch.stat p t ≤ c) : Cost.Formula p g.system :=
  Cost.weak full spans connected (g.compatible p) hc low

end CutOverlaps.History.Junction
end

/-! Sharpness of the fixed-kernel bound and the common sequence for all subcritical exponents. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
variable {A E : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : SimInput A E} {p : Law A}

namespace Sharp
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem complete : Complete E := by
  intro A _ _ _ _ g p _ _ _
  exact g.compatible p

/-- Theorem 1.3.3, sharpness with and without the uniform density and
one-dependence requirements. -/
theorem optimal (hd : 0 < Module.finrank ℝ E) {m : ℕ} (hm : 0 < m) (strict : Prop) :
    IsGLB (pool E m strict) (⌈(Module.finrank ℝ E:ℝ)/m⌉₊:ℝ) :=
  infimum E (complete E) hd hm strict

theorem bounded_examples (hd : 0 < Module.finrank ℝ E) {m : ℕ} (hm : 0 < m) :
    ∃ (A : Type) (_ : MeasurableSpace A) (_ : Fintype A) (_ : Nonempty A)
      (_ : MeasurableSingletonClass A) (g : SimInput A E) (p : ℕ → Law A),
    Series g p ⌈(Module.finrank ℝ E:ℝ)/m⌉₊ ∧ ∀ n, Ceiling (p n) m :=
  uniform_series E (complete E) hd hm

theorem common_sequence (hd : 0 < Module.finrank ℝ E) :
    ∃ (A : Type) (_ : MeasurableSpace A) (_ : Fintype A) (_ : Nonempty A)
      (_ : MeasurableSingletonClass A) (g : SimInput A E) (p : ℕ → Law A),
    Series g p 1 ∧ ∀ u : ℝ, 1 ≤ u → u < 2 →
      Tendsto (fun n => averageError (p n) u) atTop (𝓝 0) ∧
      Tendsto (fun n => normError (p n) u) atTop (𝓝 0) :=
  concentrated_series E (complete E) hd

end Sharp

end CutOverlaps.History.Junction
end

/-! Critical examples with their actual exact dimensions and fibre laws. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
variable {A E : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : SimInput A E} {p : Law A}

open CutOverlaps.History.Tail InformationTheory

/-- Theorem 1.3.4, critical examples. The system is fixed before the Young
function. All limits and exact dimensions refer to the same sequence. -/
theorem SimInput.critical (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ a b : ℕ, ∃ ha : 0 < a, ∃ hb : 1 < b,
      letI : NeZero a := ⟨ha.ne'⟩
      letI : NeZero b := ⟨(Nat.zero_lt_of_lt hb).ne'⟩
      ∃ g : SimInput (SymbolPair (Fin a) b) E, Function.Injective g.f ∧
        Cost.Spans g ∧ Cost.rotations g = Rotations.special E ∧
        (∀ i, g.r i = Example.ratio b) ∧
        ∀ Φ : ℝ → ℝ, Young Φ → ∃ p, Tail.Series g Φ p ∧
          (∀ n, g.system.Conclusion (p n)) ∧
          (∀ n, Ball.Hausdorff (g.system.measure (p n)) (Cost.actual (p n) g.system)) ∧
          Tendsto (fun n => klDiv (p n).μ (joint (p n).μ 0)) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,good⟩ := Tail.examples hd
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨(Nat.zero_lt_of_lt hb).ne'⟩
  obtain ⟨g,inj,sp,rot,ratio,all⟩ := good
  refine ⟨a,b,ha,hb,g,inj,sp,rot,ratio,fun Φ h => ?_⟩
  obtain ⟨p,s⟩ := all Φ h
  exact ⟨p,s,fun n => g.compatible (p n),fun n => (g.compatible (p n)).exact,
    s.toSharp.divergence⟩

end CutOverlaps.History.Junction
end
