import DistinctPressure.DirectSup
import Mathlib.Topology.UniformSpace.CompactConvergence

noncomputable section
open Set Filter
open scoped Topology

namespace DistinctPressure

variable {I : Set ℝ} {Ω : Type*}

/-- The pair of continuous restrictions used in the C¹ topology. -/
abbrev ChartData (I : Set ℝ) := C(I, ℝ) × C(I, ℝ)

def MarkerChart.data (A : MarkerChart I) : ChartData I :=
  (⟨fun x => A.C x, continuous_iff_continuousAt.mpr fun x =>
    (A.analytic _ x.property).continuousAt.comp continuous_subtype_val.continuousAt⟩,
   ⟨fun x => deriv A.C x, continuous_iff_continuousAt.mpr fun x =>
    (A.analytic _ x.property).deriv.continuousAt.comp continuous_subtype_val.continuousAt⟩)

def MarkerChart.affineData (A : MarkerChart I) (a b : ℝ) : ChartData I :=
  (⟨fun x => a * A.C x + b, (continuous_const.mul A.data.1.continuous).add continuous_const⟩,
   ⟨fun x => a * deriv A.C x, continuous_const.mul A.data.2.continuous⟩)

namespace AnalyticField

def column (A : MarkerChart I) (j : ℕ) : AnalyticField I :=
  ofAnalytic (fun x => A.C x ^ j / deriv A.C x)
    (fun x hx => ((A.analytic x hx).pow j).div (A.analytic x hx).deriv (A.regular hx))

def affineColumn (A : MarkerChart I) (a b : ℝ) (ha : a ≠ 0) (j : ℕ) : AnalyticField I :=
  ofAnalytic (fun x => (a * A.C x + b) ^ j / (a * deriv A.C x))
    (fun x hx => (((analyticAt_const.mul (A.analytic x hx)).add analyticAt_const).pow j).div
      (analyticAt_const.mul (A.analytic x hx).deriv) (mul_ne_zero ha (A.regular hx)))

/-- Convergence of the two continuous components implies convergence of
the column in the subspace of analytic restrictions. Only the limit needs
a denominator bounded away from zero for this argument. -/
theorem tendsto_column [CompactSpace I] {l : Filter Ω} {D : Ω → ChartData I}
    {A : MarkerChart I} (hd : Tendsto D l (𝓝 A.data)) (j : ℕ)
    (B : Ω → AnalyticField I)
    (he : ∀ t (x : I), (B t).val x = (D t).1 x ^ j / (D t).2 x) :
    Tendsto B l (𝓝 (column A j)) := by
  apply tendsto_subtype_rng.mpr
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have hf : Tendsto (fun z : Ω × I => (column A j).val z.2) (l ×ˢ 𝓝 x)
      (𝓝 ((column A j).val x)) :=
    ((column A j).val.continuous.tendsto x).comp tendsto_snd
  have hg : Tendsto (fun z : Ω × I => (B z.1).val z.2) (l ×ˢ 𝓝 x)
      (𝓝 ((column A j).val x)) := by
    simp only [he]
    have hd' : Tendsto (fun z : Ω × I => D z.1) (l ×ˢ 𝓝 x) (𝓝 A.data) :=
      hd.comp tendsto_fst
    have h₁ : Tendsto (fun z : Ω × I => (D z.1).1 z.2) (l ×ˢ 𝓝 x)
        (𝓝 (A.data.1 x)) :=
      ((continuous_fst.tendsto A.data).comp hd').eval tendsto_snd
    have h₂ : Tendsto (fun z : Ω × I => (D z.1).2 z.2) (l ×ˢ 𝓝 x)
        (𝓝 (A.data.2 x)) :=
      ((continuous_snd.tendsto A.data).comp hd').eval tendsto_snd
    exact (h₁.pow j).div h₂ (A.regular x.property)
  exact (hf.prodMk_nhds hg).mono_right (nhds_le_uniformity _)

theorem continuous_column [CompactSpace I] [TopologicalSpace Ω]
    {U : Ω → MarkerChart I} (hc : Continuous (fun ω => (U ω).data)) (j : ℕ) :
    Continuous (fun ω => column (U ω) j) := by
  apply continuous_iff_continuousAt.mpr
  intro ω
  exact tendsto_column (hc.tendsto ω) j _ (fun _ _ => rfl)

end AnalyticField

end DistinctPressure
