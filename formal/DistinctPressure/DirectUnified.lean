import DistinctPressure.DirectJetWords
import DistinctPressure.DirectStep

/-! From an analytic linearization and its normalized limiting charts
to equal-length markers and finite nonlinear jet recognition. -/

noncomputable section

open Module MeasureTheory Filter Set
open scoped Topology

namespace DistinctPressure

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The abstract operator and frame assumptions have been discharged.
The remaining inputs concern the analytic coordinate and the convergence
of normalized charts and their pullback frames. -/
theorem linearized_marker_jet_recognition {u v : ℝ} {f : ι → ℝ → ℝ}
    {h : MarkerChart (Icc u v)} (l : Linearization u v f h)
    (hn : ¬ ∀ i, ProjectiveOn (h.C '' Icc u v) (h.conjugate f i))
    (G : GermFields (Icc u v) V) (T : ι → V →ₗ[ℝ] V) (ht : PullsBack G T f)
    (p : Measure ι) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (d : ℕ) (U : (ℕ → ι) → MarkerChart (Icc u v))
    (F : (ℕ → ι) → Fin (d+1) → V) (hF : Continuous F)
    (hframe : ∀ ω, ChartFrame G (U ω) (F ω))
    (hstep : ∀ i ω, ∃ a b, ∀ x ∈ Icc u v, (U (prependLetter (i, ω))).C x =
      a * (U ω).C (f i x) + b)
    (B : ∀ n : ℕ, (Fin (n+1) → ι) → Fin (d+1) → V)
    (hlim : ∀ ω, Tendsto (fun n => B n (fun k => ω k)) atTop (𝓝 (F ω)))
    (A : ∀ n : ℕ, (Fin (n+1) → ι) → MarkerChart (Icc u v))
    (α β : ∀ n : ℕ, (Fin (n+1) → ι) → ℝ)
    (hread : ∀ n w (j : Fin (d+1)) (x : Icc u v), G.read (B n w j) x =
      (α n w * (A n w).C x + β n w) ^ j.val / (α n w * deriv (A n w).C x))
    (s : ℕ) :
    ∃ a : Fin s → ℕ → ι, ∀ᶠ n in atTop,
      let b := fun i (k : Fin (n+1)) => a i k
      let c := fun i => A n (b i)
      Function.Injective b ∧
      LinearIndependent ℝ (markerField c (@Fin.val (d+1))) ∧
      ∀ l : List (Fin s), l.Nodup → (∀ i, i ∈ l) →
        JetRecognition c (@Fin.val (d+1)) l := by
  obtain ⟨hinj, hnf⟩ := l.operator_conditions ht hn
  apply bernoulli_marker_jet_recognition isCompact_Icc isPreconnected_Icc G.read G.faithful
    p hp T hinj hnf d F hF (fun ω => (hframe ω).independent (Icc_infinite l.lt)) _
    B hlim A α β hread s
  intro i ω
  obtain ⟨a, b, hab⟩ := hstep i ω
  exact chartFrame_step (Icc_infinite l.lt) (uniqueDiffOn_Icc l.lt) ht i (l.maps i)
    (l.regular i) (hframe ω) (hframe _) hab

end DistinctPressure
