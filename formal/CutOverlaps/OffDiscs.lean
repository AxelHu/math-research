import CutOverlaps.DiscPadding
import CutOverlaps.HeightTests
import CutOverlaps.WordDerivative
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Single-difference zero estimates. This is the analytic input.
Only pointwise estimates away from a finite set of disks on the
inner domain are needed. Neither the random continuation nor a
composition with it occurs in this input. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Avoid

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {b : ℕ}

def contrast (g : A → 𝕜 → 𝕜) (u v : Word A b) :=
  fun x => composeMaps g b (extend u) x - composeMaps g b (extend v) x

theorem contrast_diff (r : RegularSystem g I J) (u v : Word A b) {x : 𝕜} (hx : x ∈ J) :
    DifferentiableAt 𝕜 (contrast g u v) x :=
  (r.word_diff b _ hx).sub (r.word_diff b _ hx)

def normGap {X : Type*} [MetricSpace X] [CompactSpace X] (f : A → Action X)
    (u v : Word A b) := dist (point f b u) (point f b v)

variable [CompactSpace I] [CompactSpace J]

def pairHeight (r : RegularSystem g I J) (u v : Word A b) :=
  height (normGap r.outer u v) (normGap r.inner u v)

def Relevant (r : RegularSystem g I J) (B N : ℕ) (u v : Word A b) : Prop :=
  0 < normGap r.inner u v ∧ pairHeight r u v ≤ magnitude (B*N)

def PointEstimate (r : RegularSystem g I J) (C T N : ℕ) (L : ℝ)
    (u v : Word A b) (x : 𝕜) : Prop :=
  normGap r.inner u v * tolerance (L*N*pairHeight r u v) ≤ ‖contrast g u v x‖ ∧
  ‖deriv (contrast g u v) x / contrast g u v x‖ ≤
    magnitude T * pairHeight r u v * magnitude (C*N)

def DiscEstimates (r : RegularSystem g I J) (B q C T N b : ℕ) (L : ℝ) : Prop :=
  ∀ u v : Word A b, Relevant r B N u v → ∃ S : Finset 𝕜,
    (S.card:ℝ) ≤ q * pairHeight r u v ∧ ∀ x ∈ I,
    (∀ y ∈ S, tolerance ((C*N:ℕ):ℝ) < dist x y) → PointEstimate r C T N L u v x

def OffDiscs (r : RegularSystem g I J) (B q : ℕ) : Prop :=
  ∀ C₀ : ℕ, ∃ C ≥ C₀, ∃ (T : ℕ) (L : ℝ), 0 ≤ L ∧
    ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, DiscEstimates r B q C T N b L

end CutOverlaps.Geometric
