import CutOverlaps.PlaceSelectPulsePool
import CutOverlaps.PlaceSelectPulseScore

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {F : RealMultipliers.OpenFamily Ω q.map}

theorem lower (c : Core F K) (real : q.real) {t : ℝ}
    (small : ENNReal.ofReal t < upperBox K) :
    ∃ p : Law A, Ergodic (shift 1) p.μ ∧ ∀ V, t ≤ p.score q.factor q.b V := by
  obtain ⟨B,C,all⟩ := choices c
  obtain ⟨m,hm,E,sub,far,many⟩ := abundant c.compact small B C
  choose w hw using fun y : E => all m hm y (sub y.property)
  have mass : (↑(B*m:ℕ)+1:ℝ) * (2:ℝ)^(t*↑(m+C:ℕ)) ≤ Fintype.card E := by
    rw [Fintype.card_coe]
    push_cast
    exact many
  obtain ⟨n,S,hn,hS,lot,W,words⟩ := pool w
    (fun y => ⟨(hw y).1,(hw y).2.1⟩) mass
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nonempty S := hS.to_subtype
  have d : Separated W q K (m+C) := by
    refine ⟨fun b => ?_,fun u v ne x hx y hy => ?_⟩
    · rw [words]
      exact (hw _).2.2.1
    rw [words,words]
    have ux := (hw u.val).2.2.2 x hx
    have vy := (hw v.val).2.2.2 y hy
    have sep := far u.val.property v.val.property (fun he => ne
      (Subtype.ext (Subtype.ext he)))
    have smallC : period (m+C) ≤ period m :=
      tolerance_anti (Nat.cast_le.mpr (Nat.le_add_right _ _))
    rw [dist_comm] at ux
    linarith [dist_triangle u.val.val (RealMultipliers.word q.map (w u.val) x) v.val.val,
      dist_triangle (RealMultipliers.word q.map (w u.val) x)
        (RealMultipliers.word q.map (w v.val) y) v.val.val,period_pos m]
  let ν := ProbabilityTheory.uniformOn (univ : Set S)
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_uniformOn
    (finite_univ) univ_nonempty
  have flat (s : S) : ν.real {s} = (Fintype.card S:ℝ)⁻¹ := by
    rw [measureReal_def,ProbabilityTheory.uniformOn_univ]
    simp
  exact ⟨law W ν,ergodic W ν,score W ν flat c real d lot⟩

end Pulse
end Variation

end CutOverlaps.History.Sets
