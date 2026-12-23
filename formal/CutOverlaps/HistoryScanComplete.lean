import CutOverlaps.HistoryScanGeometry

/-! §5.5. A clock transfer for the actual grid of the
self-conformal law, including disconnected real supports. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks
open Clock (totalDepth)
variable [Fintype A] (p : Normal F K D I V i r)
    {b : A} {z : ℂ} (chosen : Frame.Marker φ K b z)
    {N L C : ℕ} {τ : ℝ} {s h : ℕ → ℕ}
    {Z₀ : ℕ → Type} (Q : ℕ → Pack A) (n₀ : ℕ → ℕ)

include chosen
theorem complete (label : ∀ j, (Q j).R → Z₀ j) {δf δr : ℝ}
    (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s atTop atTop)
    (low : ∀ᶠ j in atTop, n₀ j ≤ L*h j) (high : ∀ᶠ j in atTop, h j ≤ n₀ j)
    (prep : ∀ᶠ j in atTop, Prepared (Q j) i b N (n₀ j) (s j) (h j))
    (pt : 0 < τ)
    (ft : ∀ c : ℕ, ∀ᶠ i in atTop,
      LowCost (Q i) φ I (label i) (c*n₀ i) ((δf+τ)*n₀ i))
    (rt : ∀ l : ℕ, 0 < l → ∀ᶠ i in atTop, Reverse (Q i) φ I (label i) l (C*l*n₀ i) ((δr+τ)*l*n₀ i)) :
    ∃ r : ℕ, ∀ᶠ i in atTop, ∀ v : ℕ, r*n₀ i ≤ v →
      FromLeft (Q i) p (label i) v ≤ (δf + δr + 5*τ)*n₀ i :=
  single p Q n₀ label pt pn ft rt (rows p chosen Q n₀ pn ps low high prep C pt)

end CutOverlaps.History.Sets.Scan
