import CutOverlaps.PlaceSelectRiserMake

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

def Branch (d : Disks.Ground F K D I V i r)
    {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S)
    (n P N T J H : ℕ) (ε ζ bill : ℝ) : Prop :=
  ∀ [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ],
    (∀ x, κ.real {x} = d.base.mass n x) → ∀ hn : 0 < n,
    let u := Shield.front d.base k.a hn
    let m := Shield.repeats d.base W Q n
    let q := k.box.draw u Q κ m
    let cap := k.box.caption d.base Q u κ m (P*n)
    Scan.Prepared q k.i k.y N n t h ∧
    (∀ l : ℕ, Scan.Reverse q φ I cap l (T*l*n) (ε*l*n)) ∧
    ∀ error : ℝ, bill ≤ error →
      P*n ≤ depth (Layout.first n/8) →
      m * Q.q.limit d.base ≤ Dictionary.price (Q.q.roll m) (Q.q.oldTag d.base k.a (P*n)) + error →
      Scan.FromLeft q d.base cap (depth (Layout.first n/2)) ≤ 3*ε*n →
      ∃ z : Shield.Stage d.base W Q H n J (2*d.P) ε ζ 6, z.error = error

def Forward (d : Disks.Ground F K D I V i r)
    {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S) (ε : ℝ) (P : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∀ τ : ℝ, 0 < τ → ∀ᶠ e in atTop,
    let n := u e
    let w := List.replicate (clock ε n) i
    let m := Shield.repeats d.base W Q n
    ∀ hn : 0 < n, P*n ≤ depth (Layout.first n/8) ∧
      m * Q.q.limit d.base ≤ Dictionary.price (Q.q.roll m) (Q.q.oldTag d.base w (P*n)) + τ*n ∧
      Affordable d.base W Q (Shield.front d.base w hn) w P C ε

theorem forward (d : Disks.Ground F K D I V i r)
    {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S) (pos : 0 < ε) (start : ℕ) :
    ∃ P ≥ start, ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ e, 0 < u e) ∧ Forward d Q ε P u := by
  obtain ⟨P,big,u,grow,live,ok⟩ := baseline d.base W Q (fun n => List.replicate (clock ε n) i)
    start pos
  refine ⟨P,big,u,grow,live,fun C τ pt => ?_⟩
  filter_upwards [ok C τ pt] with e h
  intro n w m hn
  exact ⟨(h hn).1,(h hn).2.1,(h hn).2.2.2⟩

end Riser

end CutOverlaps.History.Sets
