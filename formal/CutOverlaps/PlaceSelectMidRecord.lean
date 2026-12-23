import CutOverlaps.PlaceSelectWatchFinal

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [Fintype X]
    [MeasurableSpace Y]
    [MeasurableSpace Γ]
    [MeasurableSpace U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ

/-- Read the new letter as a target, known prefix data, independent
gate and independent suffix. This is a pushforward identity, so other
record coordinates can be retained. -/
structure Cut (q : Pack A) (a : Target φ I M n X) (κ : Measure X) (ρ : Measure Y)
    (γ : Measure Γ) (ν : Measure U) where
  target : q.R → X
  shown : q.R → Y
  gate : q.R → Γ
  tail : q.R → U
  front : Y → List A
  short : Y → List A
  door : Γ → List A
  last : U → List A
  spelling : ∀ z, q.word z = front (shown z) ++
    (a.word (target z) ++ (short (shown z) ++ (door (gate z) ++ last (tail z))))
  law : MeasurePreserving (fun z => ((target z,shown z),gate z,tail z))
    q.ν ((κ.prod ρ).prod (γ.prod ν))

namespace Cut
variable (f : Cut q a κ ρ γ ν) (p : Normal F K D I V i r)

def seed (z : U × K) := run (f.last z.1) z.2

include p in
theorem seed_mem (z : U × K) : f.seed z ∈ I :=
  interior_subset (p.sub (p.core.stable _ z.2.property))

include p in
theorem measurable [Fintype U] [MeasurableSingletonClass U] : Measurable (f.seed (K := K)) := by
  have h : ∀ u, Continuous (fun z : K => run (f.last u) z) := fun u =>
    ((F.hol _).continuousOn.mono
      (show K ⊆ Ω from fun _ hz => p.base (interior_subset (p.sub hz)))).restrict
  exact measurable_from_prod_countable_right fun u => (h u).measurable

def joint (w : Path q.R) : Γ × (U × K) :=
  (f.gate (w 0),f.tail (w 0),q.seed p (shift 1 w))

variable [Fintype Y] [Fintype Γ] [Fintype U]

theorem split :
    MeasurePreserving (fun w : Path q.R =>
      ((f.target (w 0),f.shown (w 0)),f.joint p w)) q.paths
      ((κ.prod ρ).prod (γ.prod (ν.prod (q.seedLaw p)))) := by
  have first := (f.law.prod (MeasurePreserving.id (q.seedLaw p))).comp (q.seed_joint p)
  have second := (measurePreserving_prodAssoc (κ.prod ρ) (γ.prod ν) (q.seedLaw p)).comp first
  exact ((MeasurePreserving.id (κ.prod ρ)).prod
    (measurePreserving_prodAssoc γ ν (q.seedLaw p))).comp second

variable [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Γ] [MeasurableSingletonClass U]

def fresh : Probe.Fresh q.paths ((symbol f.target).pair (symbol f.shown))
    γ (ν.prod (q.seedLaw p)) := by
  refine Probe.Fresh.from_joint _ (fun x => (f.target (x 0),f.shown (x 0)))
    (f.joint p) (f.split p) ?_
  intro x y same
  exact Prod.mk.inj same.symm

omit [Fintype A] [IsProbabilityMeasure ρ]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Γ] [MeasurableSingletonClass U] in
theorem shown_map :
    MeasurePreserving (fun w : Path q.R => f.shown (w 0)) q.paths ρ :=
  (show MeasurePreserving Prod.snd (κ.prod ρ) ρ from ⟨measurable_snd,Measure.snd_prod⟩).comp
    ((show MeasurePreserving Prod.fst ((κ.prod ρ).prod (γ.prod ν)) (κ.prod ρ) from
      ⟨measurable_fst,Measure.fst_prod⟩).comp (f.law.comp q.head_map))

end Cut
end Mid

end CutOverlaps.History.Sets
