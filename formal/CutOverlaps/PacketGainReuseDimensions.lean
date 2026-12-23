import CutOverlaps.PacketGainReuseTrials

/-! From two physical experiments to the pressure and dimension
conclusion. All window, profile, spectral and posterior estimates
are now consequences. The experiment hypotheses specify the raw
records, the two directions of the clock, and the probe tests. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter Topology Defect Pressure.Covers
open scoped ENNReal

variable (G : Generators σ) (K : Set unitInterval)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (good : ∀ q : Source K, Original G q → Prop)

def Experiments : Prop :=
  ∀ small : (dimH K).toReal < 1,
    let law := G.family.system.law_admissible ENNReal.toReal_nonneg small.le
    Singles G analytic h law ∨ ∃ (b : ℝ) (hb : 0 < b), Triples G analytic h law good b hb

theorem experiment_rows (test : Experiments G K analytic h good) :
    RowGeometry G K (fun i : Inventory G good => i.1) := by
  intro small
  have law := G.family.system.law_admissible ENNReal.toReal_nonneg small.le
  rcases test small with single | ⟨b,hb,triples⟩
  · exact Or.inl (direct G analytic h law (single_tests G analytic h law single))
  · exact Or.inr ⟨b,hb,repeated_rows G analytic h law good hb
      (repeated_tests G analytic h law good hb triples)⟩

theorem experiment_inputs (compact : IsCompact K) (live : K.Nonempty)
    (test : Experiments G K analytic h good) :
    Profile.Inputs G K (fun i : Inventory G good => i.1.data) :=
  row_inputs G K _ compact live (experiment_rows G K analytic h good test)

theorem experiment_dimensions [Nonempty (Inventory G good)]
    (compact : IsCompact K) (live : K.Nonempty)
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (test : Experiments G K analytic (invariant_of_equation hinv) good) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) :=
  Profile.pressure_and_dimensions G K hinv live
    (experiment_inputs G K analytic (invariant_of_equation hinv) good compact live test)

end DistinctPressure.PacketGain
