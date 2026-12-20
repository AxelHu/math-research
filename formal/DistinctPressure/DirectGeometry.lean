import DistinctPressure.DirectUnified
import DistinctPressure.DirectChartLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
Geometric interface. Positive words are formed by actual composition
and the normed space consists of analytic restrictions with the sup norm.
Only chart convergence is supplied, not the operators or the frames.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DistinctPressure

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Equal-length direct sums and uniform nonlinear identification.
The geometric inputs are a linearizing chart, nonprojectivity in that chart
and uniform C¹ convergence of normalized word maps to analytic charts. -/
theorem geometric_marker_jet_recognition {u v : ℝ} (huv : u < v)
    (f : ι → MarkerChart (Icc u v)) (h : MarkerChart (Icc u v))
    (hm : ∀ i, MapsTo (f i).C (Icc u v) (Icc u v))
    (hfix : ∀ x ∈ Icc u v, ∃ i, (f i).C x ≠ x)
    (hlin : ∃ i a, a ≠ 0 ∧ |a| < 1 ∧ ∀ x ∈ Icc u v, h.C ((f i).C x) = a * h.C x)
    (hn : ¬ ∀ i, ProjectiveOn (h.C '' Icc u v) (h.conjugate (fun k => (f k).C) i))
    (p : Measure ι) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (U : (ℕ → ι) → MarkerChart (Icc u v))
    (α β : ∀ n : ℕ, (Fin (n+1) → ι) → ℝ) (hα : ∀ n w, α n w ≠ 0)
    (hlim : TendstoUniformly (wordData h f hm α β) (fun ω => (U ω).data) atTop)
    (d s : ℕ) :
    ∃ a : Fin s → ℕ → ι, ∀ᶠ n in atTop,
      let b := fun i (k : Fin (n+1)) => a i k
      let c := fun i => wordChart h f hm n (b i)
      Function.Injective b ∧
      LinearIndependent ℝ (markerField c (@Fin.val (d+1))) ∧
      ∀ l : List (Fin s), l.Nodup → (∀ i, i ∈ l) →
        JetRecognition c (@Fin.val (d+1)) l := by
  let l : Linearization u v (fun i => (f i).C) h :=
    ⟨huv, hm, fun i _ hx => (f i).regular hx, hlin, hfix⟩
  let F := fun ω (j : Fin (d+1)) => AnalyticField.column (U ω) j.val
  let B := fun n w (j : Fin (d+1)) => AnalyticField.affineColumn (wordChart h f hm n w)
    (α n w) (β n w) (hα n w) j.val
  have hc : Continuous (fun ω => (U ω).data) :=
    hlim.continuous (Eventually.of_forall (continuous_wordData h f hm α β)).frequently
  have hF : Continuous F := continuous_pi fun j => AnalyticField.continuous_column hc j.val
  have ht := AnalyticField.pullsBack (fun i => (f i).C) (fun i => (f i).analytic) hm l.regular
  have hb (ω : ℕ → ι) : Tendsto (fun n => B n (fun k => ω k)) atTop (𝓝 (F ω)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact AnalyticField.tendsto_column (hlim.tendsto_at ω) j.val _ (fun _ _ => rfl)
  exact linearized_marker_jet_recognition l hn (AnalyticField.fields _) _ ht p hp d U F hF
    (fun _ _ _ => rfl) (chart_limit_step huv h f hm α β U hlim.tendsto_at)
    B hb (wordChart h f hm) α β (fun _ _ _ _ => rfl) s

end DistinctPressure
