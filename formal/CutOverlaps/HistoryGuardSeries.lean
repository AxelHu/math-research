import CutOverlaps.HistorySetsChartResult
import CutOverlaps.HistorySimNormalize
import CutOverlaps.PlaceNarrow

/-! A positive-pressure pool of complex similarities with one
linear part at each length. The uniform prefix condition need only
hold along this sequence of lengths. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

def lin (q : Sim.Frame A) (w : List A) : ℂ := (w.map q.a).prod

def shift (q : Sim.Frame A) (w : List A) : ℂ := RealMultipliers.word q.map w 0

structure Series (q : Sim.Frame A) (s : ℝ) where
  n : ℕ → ℕ
  go : Tendsto n atTop atTop
  W : ℕ → Finset (List A)
  live : ∀ i, (W i).Nonempty
  len : ∀ i, ∀ w ∈ W i, w.length = n i
  same : ∀ i, ∀ w ∈ W i, ∀ u ∈ W i, lin q w = lin q u
  single : ∀ i, InjOn (shift q) ↑(W i)
  large : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, ∀ w ∈ W i,
    Real.exp (δ * n i) ≤ ((W i).card : ℝ) * ‖lin q w‖^s
  p : A → ℝ
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ w ∈ W i, ∀ j ≤ n i, ∀ a : A,
    |((w.take j).count a : ℝ) - p a * j| ≤ ε * n i

end CutOverlaps.History.Sets.Guard
