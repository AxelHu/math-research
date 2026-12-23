import CutOverlaps.HistoryOrientGain
import CutOverlaps.PlaceSelectSplitBatch

/-! Profile estimates stable under adjoining arbitrary independent
tails. A short gate also records which bridge choices are public. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

def band (q : ℕ → ℝ) (J : ℕ) (δ : ℝ) (u n : ℕ) :=
  ∑ v ∈ Finset.Ico u (u+n), gap q J δ v

def run (φ : A → ℂ → ℂ) (U : X → List A) (z : Y → ℂ) (w : X × Y) :=
  RealMultipliers.word φ (U w.1) (z w.2)

def watch (φ : A → ℂ → ℂ) (P : List A) (U : X → List A) (z : Y → ℂ) :=
  RealMultipliers.word φ P ∘ run φ U z

structure Good (d : Disks.Ground F K D I V i r) (J : ℕ) (δ : ℝ)
    (b c j : ℕ) {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (U : X → List A) : Prop where
  low : ∀ x, (b:ℝ) ≤ Split.loss φ I (U x)
  high : ∀ x, Split.fee d (U x) ≤ b+c
  bound : ∀ {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (τ : Measure Z) [IsProbabilityMeasure τ] (z : Z → ℂ), (∀ x, z x ∈ K) → ∀ P : List A,
      band (level (μ.prod τ) (watch φ P U z)) J δ ⌈Split.loss φ I P⌉₊ b ≤ j*(δ*J)

structure Small (d : Disks.Ground F K D I V i r) (n W N J : ℕ) (δ a η : ℝ) (c : ℕ)
    {Γ H : Type} [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (γ : Measure Γ) [IsProbabilityMeasure γ] (G : Γ → List A)
    (idx : Γ → H) (label : Cells Γ) : Prop where
  batch : Split.Batch d n W a c γ G
  profile : Good d J δ (W*n) c c γ G
  price : a*((W:ℝ)*n) ≤ Dictionary.price γ id
  apart : ∀ u v, idx u = idx v → ∀ x ∈ I, ∀ y ∈ I,
    RealMultipliers.word φ (G u) x = RealMultipliers.word φ (G v) y → u = v
  thin : ∀ u v, v ∈ label.atPoint u → ∀ x ∈ I,
    dist (RealMultipliers.word φ (G u) x) (RealMultipliers.word φ (G v) x) ≤ period N
  rich : ∀ z ∈ K, (D-η)*N ≤ entropy γ univ
    (Lens.polar D N (fun v => deriv (RealMultipliers.word φ (G v)) z)) label

end CutOverlaps.History.Oriented
