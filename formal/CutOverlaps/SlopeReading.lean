import CutOverlaps.SampledSlope
import CutOverlaps.LocalTiles

/-! A coordinate recording of actual word derivatives with
at most two Lipschitz charts. The chart index is used only for
counting. It is never revealed as an extra observation. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Phase

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J} {l B L : ℕ}

structure Readout (𝕜 K : Type*) [MeasurableSpace 𝕜] where
  value : 𝕜 → K → ℝ
  tag : 𝕜 → Bool
  measurable : ∀ i, Measurable (fun z => value z i)

namespace Readout

variable (f : Readout 𝕜 K) (s : Presentation r.inner K)

def vector (y : Path A) (G : Word A l) := f.value (slope g G (s.point y))

def side (y : Path A) (G : Word A l) := f.tag (slope g G (s.point y))

def cells (L : ℕ) (y : Path A) : Cells (Word A l) := grid L (f.vector s y)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem same_vector (x y : Path A) (eq : ∀ i, 0 ≤ i → x i = y i) :
    f.vector (l := l) s x = f.vector s y := by
  funext G
  rw [vector,vector,point_future s x y eq]

theorem future (x y : Path A) (eq : ∀ i, 0 ≤ i → x i = y i) :
    f.cells (l := l) s L x = f.cells s L y := by
  rw [cells,cells,f.same_vector s x y eq]

theorem compare [Fintype K] [CompactSpace I] [CompleteSpace 𝕜] [BorelSpace 𝕜]
    (G T : Word A l) : MeasurableSet {y | T ∈ (f.cells s L y).atPoint G} :=
  grid_compare L (fun G i => (f.measurable i).comp (slope_measurable s G)) G T

end Readout

structure Bands (f : Readout 𝕜 K) (s : Presentation r.inner K)
    (rank : Word A l → ℕ) (L B : ℕ) : Prop where
  levels : ∀ G, rank G ≤ B*L
  size : ∀ y G i, |f.vector s y (l := l) G i| ≤ B*(L:ℝ)
  norm : ∀ y G, ‖scaled g rank G (s.point y)‖ ≤ B
  chart : ∀ y G T, rank G = rank T → f.side s y G = f.side s y T →
    ∀ i, |f.vector s y G i - f.vector s y T i| ≤
      B * ‖scaled g rank G (s.point y) - scaled g rank T (s.point y)‖

end CutOverlaps.Angles
