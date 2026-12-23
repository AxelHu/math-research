import CutOverlaps.PlaceSelectRiserPlace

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

variable {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S)
    (p : Lens.Precision D (ε/10) θ) (atlas : Locate.Atlas I V)
    {c₀ : ℝ} {label : Cells k.Γ} {F₀ : ℕ}

def TestGate (d : Disks.Ground F K D I V i r) (p : Lens.Precision D (ε/10) θ)
    (C L G F₀ b R n : ℕ) (ζ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {μ : X → ℝ}
    {a : Target φ I (Fintype.card A) n X} {q : Pack A}
    {W : Plan φ I (Fintype.card A)} {l : ℕ}
    (v : Layout W a q μ l (span b R)),
    q.Contracts φ I (6*G*L*n) → Split.Uniform d q n L C (R+4) θ p.β →
    q.Macro φ I K D (6*G*L*n) F₀ (10*G) (20*G) p.η →
    v.Detects d.base ε ζ 6

def Inputs (d : Disks.Ground F K D I V i r) (p : Lens.Precision D (ε/10) θ)
    (a δ : ℝ) (B₀ C L G F₀ R n : ℕ) : Prop :=
  (∀ q : Pack A, Split.Batch d n (B₀+6*G*L) a ((C*n:ℕ):ℝ) q.ν q.word →
    Split.Uniform d q n L C (R+4) θ p.β) ∧
    ∀ q : Pack A, Oriented.Cut q k.L k.T j →
      Oriented.Good d j δ (6*G*L*n) (C*n) (C*n) q.ν q.word →
      q.Macro φ I K D (6*G*L*n) F₀ (10*G) (20*G) p.η

def cost (d : Disks.Ground F K D I V i r) (δ₀ : Distortion.Data φ I) (c₀ : ℝ) (c : ℕ) :=
  max 6 (5*Split.tax d + c₀ + c + 3*Shield.toll δ₀)

def Rows (d : Disks.Ground F K D I V i r)
    {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S) (ε : ℝ) (n P N T H : ℕ) : Prop :=
  ∀ [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ] (hn : 0 < n),
    let u := Shield.front d.base k.a hn
    let m := Shield.repeats d.base W Q n
    let q := k.box.draw u Q κ m
    let cap := k.box.caption d.base Q u κ m (P*n)
    k.box.Short u Q m H →
      Scan.Prepared q k.i k.y N n t h ∧
      ∀ l : ℕ, Scan.Reverse q φ I cap l (T*l*n) (ε*l*n)

end Riser

end CutOverlaps.History.Sets
