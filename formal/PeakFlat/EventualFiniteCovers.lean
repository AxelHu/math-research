import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summably exceptional finite covers produce a full-mass countable
union of eventual-cover sets, together with their Hausdorff bound.
The finite counts remain available for an upper box estimate. -/
noncomputable section
namespace PeakFlat.EventualFiniteCovers
open MeasureTheory Measure Filter Topology Set Finset
open scoped ENNReal NNReal Topology MeasureTheory
variable {V : Type*} [EMetricSpace V] [MeasurableSpace V]
variable {I : Type*}

def finiteCover (A : Finset I) (cell : I→Set V) := ⋃ z∈A,cell z

def eventualCover (A : ℕ→Finset I) (cell : ℕ→I→Set V) (N : ℕ) :=
  ⋂ n : ℕ,⋂ (_ : N≤n),finiteCover (A n) (cell n)

def fullCover (A : ℕ→Finset I) (cell : ℕ→I→Set V) :=
  ⋃ N : ℕ,eventualCover A cell N

omit [EMetricSpace V] in
theorem fullCover_ae (ν : Measure V) [IsProbabilityMeasure ν]
    (A : ℕ→Finset I) (cell : ℕ→I→Set V)
    (hExc : (∑' n,ν (finiteCover (A n) (cell n))ᶜ)≠⊤) :
    ν (fullCover A cell)=1 := by
  have hE := ae_eventually_notMem (μ:=ν) hExc
  have hS : ∀ᵐ x ∂ν,x∈fullCover A cell := hE.mono (fun x hx=>by
    have H : ∀ᶠ n : ℕ in atTop,x∈finiteCover (A n) (cell n) :=
      hx.mono (fun n hn=>by simpa only [mem_compl_iff,not_not] using hn)
    obtain ⟨N,hN⟩ := eventually_atTop.mp H
    exact mem_iUnion.mpr ⟨N,mem_iInter.mpr (fun n=>mem_iInter.mpr (hN n))⟩)
  have hEq : fullCover A cell=ᵐ[ν] Set.univ :=
    hS.mono (fun x hx=>propext (iff_of_true hx (mem_univ x)))
  rw [measure_congr hEq,measure_univ]

omit [MeasurableSpace V] [EMetricSpace V] in
theorem eventualCover_subset (A : ℕ→Finset I) (cell : ℕ→I→Set V) {N n : ℕ} (h : N≤n) :
    eventualCover A cell N⊆⋃ z : A n,cell n z := by
  intro x hx
  have H := (mem_iInter.mp ((mem_iInter.mp hx) n)) h
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp H
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

variable [BorelSpace V]
theorem eventualCover_dimH_le (A : ℕ→Finset I) (cell : ℕ→I→Set V)
    (r : ℕ→ℝ≥0∞) (hR : Tendsto r atTop (𝓝 0))
    (hDiam : ∀ᶠ n : ℕ in atTop,∀ z∈A n,Metric.ediam (cell n z)≤r n)
    {s : ℝ≥0}
    (hContent : Tendsto (fun n : ℕ=>(↑((A n).card):ℝ≥0∞)*(r n)^((s:ℝ))) atTop (𝓝 0)) (N : ℕ) :
    dimH (eventualCover A cell N)≤s := by
  classical
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  have h := hausdorffMeasure_le_liminf_sum (ι:=fun n=>(A n : Set I)) (s:=(eventualCover A cell N))
    (d:=(s:ℝ)) r hR (fun n z=>cell n z) (hDiam.mono (fun n hn z=>hn z z.2))
    ((eventually_ge_atTop N).mono (fun _ hn=>eventualCover_subset A cell hn))
  have hSum : ∀ᶠ n : ℕ in atTop,
      (∑ z : A n,Metric.ediam (cell n z)^((s:ℝ)))≤(↑((A n).card):ℝ≥0∞)*(r n)^((s:ℝ)) := by
    filter_upwards [hDiam] with n hn
    have HH := Finset.sum_le_sum (s:=(Finset.univ : Finset (A n))) (fun z _=>
      ENNReal.rpow_le_rpow (hn z z.2) s.2)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] using HH
  have hLim := liminf_le_liminf hSum
  rw [hContent.liminf_eq] at hLim
  have H := h.trans hLim
  exact ne_of_lt (H.trans_lt ENNReal.zero_lt_top)

theorem fullCover_dimH_le (A : ℕ→Finset I) (cell : ℕ→I→Set V)
    (r : ℕ→ℝ≥0∞) (hR : Tendsto r atTop (𝓝 0))
    (hDiam : ∀ᶠ n : ℕ in atTop,∀ z∈A n,Metric.ediam (cell n z)≤r n)
    {s : ℝ≥0}
    (hContent : Tendsto (fun n : ℕ=>(↑((A n).card):ℝ≥0∞)*(r n)^((s:ℝ))) atTop (𝓝 0)) :
    dimH (fullCover A cell)≤s := by
  unfold fullCover
  rw [dimH_iUnion]
  exact iSup_le (eventualCover_dimH_le A cell r hR hDiam hContent)

#print axioms fullCover_ae
#print axioms fullCover_dimH_le
end PeakFlat.EventualFiniteCovers
