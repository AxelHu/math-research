import CutOverlaps.PacketGainSampleSingle
import CutOverlaps.PacketGainSamplePrepared

/-! The sole clock theorem used below is stated for any growing
sequence of actual draws, before choosing reports or their accuracy. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter
namespace Stage


def Geometry (G : Generators σ) (K : Set unitInterval) (f g : σ) : Prop :=
  ∀ (N : ℕ) (n s h : ℕ → ℕ) (q : ℕ → Source K),
    Tendsto n atTop atTop → Tendsto s atTop atTop →
    (∃ J : ℕ, ∀ᶠ i in atTop, n i ≤ J*h i) →
    (∀ᶠ i in atTop, h i ≤ N*n i) →
    (∀ᶠ i in atTop, Clock.Prepared G (q i) f g N (n i) (s i) (h i)) →
    ∀ C : ℕ, ∀ τ : ℝ, 0 < τ → Clock.Rows q n (fun i => Clock.width (q i)) C τ

omit [Fintype σ] [Nonempty σ] in
theorem different (G : Generators σ) (f : σ)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x) :
    ∃ g, ¬ ∃ x ∈ unitInterval, G.map f x = x ∧ G.map g x = x := by
  by_contra! all
  obtain ⟨x,hx,fix,_⟩ := all f
  refine moves ⟨x,hx,?_⟩
  intro i
  obtain ⟨y,hy,fy,iy⟩ := all i
  have shrink := G.upper f ⟨x,hx⟩ ⟨y,hy⟩
  change dist (G.map f x) (G.map f y) ≤ G.hi * dist x y at shrink
  rw [fix,fy] at shrink
  have eq : x = y := by
    by_contra ne
    exact (not_lt_of_ge shrink) (mul_lt_of_lt_one_left (dist_pos.mpr ne) G.hi_lt)
  simpa only [eq] using iy

end Stage
end DistinctPressure.PacketGain
