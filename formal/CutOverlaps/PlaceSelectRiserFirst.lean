import CutOverlaps.PlaceSelectPortFinal
import CutOverlaps.HistoryOrientGates

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Riser
open Shield Cells Dictionary DistinctPressure DistinctPressure.PacketGain Port

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {B₀ V₀ C L G H R P T c : ℕ} {ε ζ θ β δ a : ℝ}
local notation "run" => RealMultipliers.word φ
abbrev Before (s j t h : ℕ) := Clock.Dial t h × Fin s × Selector j × Fin s

abbrev beforeLaw (s j t h : ℕ) : Measure (Before s j t h) :=
  (Clock.dialLaw t h).prod ((Cylinder.coin s).prod ((Oriented.selector j).prod (Cylinder.coin s)))

def separate (v : k.Y) : Before s j t h × k.H.X :=
  ((v.1,v.2.1,v.2.2.1,v.2.2.2.1),v.2.2.2.2)

def stem (z : Before s j t h) :=
  Oriented.link k.L k.T z.2.2.1 ++ (k.a ++ k.B z.2.2.2)

omit [Fintype A] [NeZero s] [NeZero j] in
theorem split_law : MeasurePreserving (separate k) k.ρ ((beforeLaw s j t h).prod k.H.ν) := by
  let α := Clock.dialLaw t h
  let μ := Cylinder.coin s
  let ν := Oriented.selector j
  have first := (MeasurePreserving.id α).prod ((MeasurePreserving.id μ).prod
    (measurePreserving_prodAssoc ν μ k.H.ν).symm)
  have second := (MeasurePreserving.id α).prod (measurePreserving_prodAssoc μ (ν.prod μ) k.H.ν).symm
  exact (measurePreserving_prodAssoc α (μ.prod (ν.prod μ)) k.H.ν).symm.comp
    (second.comp first)

omit [Fintype A] [NeZero s] [NeZero j] in
theorem stem_len (margin : k.Margins n) (z : Before s j t h) :
    (stem k z).length ≤ 3*n := by
  let y : k.Y := (z.1,z.2.1,z.2.2.1,z.2.2.2,Classical.arbitrary k.H.X)
  exact (margin.stem y).trans (Nat.mul_le_mul_left _ margin.high)

omit [Fintype A] [NeZero s] [NeZero j] in
theorem first_eq (y : k.Y) :
    k.inner y = stem k (separate k y).1 ++ k.H.word (separate k y).2 :=
  k.inner_eq y

variable (φ)

def Initial (H : Split.Draw A) (M J V₀ n : ℕ) : Prop :=
  ∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (P : Y → List A),
    (∀ y, (P y).length ≤ 3*n) →
    (∀ z : Y × H.X, Locate.attr φ (P z.1 ++ H.word z.2) ≤
      period (V₀*n+(Mid.roof J+1)*n)) ∧
    Locate.Power (ρ.prod H.ν) (fun y => run (P y.1 ++ H.word y.2) 0)
      (V₀*n) (period ((3*M+Mid.roof J+1)*n))

omit [Fintype A] in
theorem initial (margin : k.Margins n) (st : Initial φ k.H M J V₀ n) :
    (∀ y, Locate.attr φ (k.inner y) ≤ period (V₀*n+(Mid.roof J+1)*n)) ∧
    Locate.Power k.ρ (fun y => run (k.inner y) 0)
      (V₀*n) (period ((3*M+Mid.roof J+1)*n)) := by
  obtain ⟨low,wide⟩ := st (beforeLaw s j t h) (stem k) (stem_len k margin)
  constructor
  · intro y
    rw [first_eq]
    exact low _
  intro z
  have bound := wide z
  rw [← (split_law k).measureReal_preimage
    (Set.toFinite _ |>.measurableSet.nullMeasurableSet)] at bound
  simp only [first_eq]
  exact bound

end Riser

end CutOverlaps.History.Sets
