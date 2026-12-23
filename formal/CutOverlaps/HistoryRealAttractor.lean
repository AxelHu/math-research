import CutOverlaps.HistoryRealProjectiveAttractor
import CutOverlaps.PlaceSelectFieldFinal

/-! The interval theorem in the original hypotheses. These include
no invariant-set, overlap, pressure or probabilistic inputs. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

open Defect Pressure.Covers
open scoped ENNReal
variable [Fintype A] [Nonempty A]

variable {φ : A → ℝ → ℝ} {σ ρ : ℝ}

def generators (an : ∀ i, AnalyticOnNhd ℝ (φ i) unitInterval)
    (maps : ∀ i, MapsTo (φ i) unitInterval unitInterval)
    (lo : 0 < σ) (hi : ρ < 1)
    (bound : ∀ i, ∀ x ∈ unitInterval, σ ≤ |deriv (φ i) x| ∧ |deriv (φ i) x| ≤ ρ) :
    Generators A :=
  ⟨φ,maps,fun i x hx => (an i x hx).differentiableAt,σ,ρ,lo,hi,bound⟩

def Formula (G : Generators A) (K : Set unitInterval) : Prop :=
  ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
    let L := (Subtype.val : unitInterval → ℝ) '' K
    let d := ENNReal.ofReal (min 1 s)
    (dimH L = d ∧ packing L = d ∧ lowerBox L = d ∧ upperBox L = d) ∧
      Tendsto (quotient L) (𝓝[>] 0) (𝓝 (min 1 s))

theorem interval
    (an : ∀ i, AnalyticOnNhd ℝ (φ i) unitInterval)
    (maps : ∀ i, MapsTo (φ i) unitInterval unitInterval)
    (lo : 0 < σ) (hi : ρ < 1)
    (bound : ∀ i, ∀ x ∈ unitInterval, σ ≤ |deriv (φ i) x| ∧ |deriv (φ i) x| ≤ ρ)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, φ i x = x) :
    let G := generators an maps lo hi bound
    (∃! K, InvariantSet G K) ∧
      ∀ K, InvariantSet G K → Formula G K ∧
        ∀ m n, ∀ g ∈ G.family.system.maps m, ∀ h ∈ G.family.system.maps n,
          (∀ x ∈ K, g • x = h • x) → g = h := by
  let G := generators an maps lo hi bound
  obtain ⟨b,_⟩ := lift (G := G) an moves isOpen_univ (subset_univ _)
  exact ⟨b.invariant_set,fun _ inv =>
    ⟨dimensions (G := G) Places.closure an moves inv.1 inv.2.1 inv.2.2,
      fun _ _ _ hg _ hh => b.detects inv hg hh⟩⟩

end CutOverlaps.History.Sets.IntervalCase
