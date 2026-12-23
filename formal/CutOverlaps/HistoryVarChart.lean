import CutOverlaps.HistoryVarLabels

/-! The set theorem in any prescribed homothetic coordinate.
The coordinate can be unbounded a priori. The entropy rates are
computed on the actual quotient maps and the dimension is that of the
untransformed attractor. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open RealMultipliers DistinctPressure.Pressure.Covers
variable {K Ω : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f} {o : ℂ}

open Components

def Formula (Ω K : Set ℂ) (f : A → ℂ → ℂ) (a : A → ℝ) (b : A → ℂ) : Prop :=
  productLabel (onQuotient a b ⊥) = originalLabel f Ω ∧
  (∀ p : Law A,
    0 < p.chi a ∧
    (∀ V, Tendsto (fun n : ℕ => p.cost (onQuotient a b V) n / n) atTop
      (𝓝 (p.rate (onQuotient a b V)))) ∧
    p.rate (onQuotient a b ⊤) = 0 ∧
    ∃ x, IsLeast (range (p.score a b)) x) ∧
  ∃ d : ℝ, 0 ≤ d ∧ Result K d ∧ IsLUB (values a b) d

theorem dimensions {d : ℝ} (live : K.Nonempty) (nn : 0 ≤ d)
    (hd : dimH K = ENNReal.ofReal d) (up : upperBox K ≤ ENNReal.ofReal d) :
    Result K d := by
  have lo := hd.symm.trans_le (dimH_le_lower K)
  exact ⟨⟨hd,le_antisymm ((packing_le_upper K).trans up)
      (hd.symm.trans_le (dimH_le_packing K)),
    le_antisymm ((lower_le_upper K).trans up) lo,
    le_antisymm up (lo.trans (lower_le_upper K))⟩,quotient_limit live nn lo up⟩

theorem chart (c : Core F K) {h : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ h Ω) (inj : InjOn h Ω) (a : A → ℝ) (b : A → ℂ)
    (eq : ∀ i, ∀ z ∈ Ω, h (f i z) = (a i:ℂ) * h z + b i) : Formula Ω K f a b := by
  obtain ⟨m,B,pos,real,slopes,scales⟩ := Sim.prescribed F hol inj a b eq
  let C : Change F m.family m.h m.k := ⟨m.chart,m.eq⟩
  refine ⟨original m pos slopes scales F real,?_,?_⟩
  · intro p
    have clock : 0 < p.chi a := by
      rw [←funext slopes]
      exact p.chi_pos real
    exact ⟨clock,fun _ => p.limit _,p.plane a b,minimum p b clock⟩
  have all := controls (C.image c) real
  rw [C.dim_eq c,C.box_eq c] at all
  obtain ⟨nn,hd,up,lub⟩ := all
  exact ⟨_,nn,dimensions c.live nn hd up,by rw [unscaled m pos slopes scales]; exact lub⟩

theorem model (c : Core F K) (r : RealModel Ω f) : Formula Ω K f r.a (displacement r) := by
  refine chart c r.chart.hol r.chart.left.injOn _ _ ?_
  intro i z hz
  rw [r.action _ _ hz,displacement,RealModel.centres]
  ring

end CutOverlaps.History.Sets.Variation
