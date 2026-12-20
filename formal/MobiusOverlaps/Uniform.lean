import MobiusOverlaps.Truncation
import MobiusOverlaps.Randomized

/-! The cutoff is uniform in the index. This permits moving cuts,
different deterministic observations and length-dependent kernels. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace MobiusOverlaps.Cuts

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def Uniformly (P Q : ι → Measure X) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ D : ℝ, 1 ≤ D ∧ ∀ i, Controls (P i) (Q i) D η

variable {P Q R : ι → Measure X}

theorem Uniformly.refl (P : ι → Measure X) : Uniformly P P := by
  intro η _
  refine ⟨1, le_rfl, fun _ _ _ _ => ?_⟩
  simp

theorem Uniformly.trans (a : Uniformly P Q) (b : Uniformly Q R) : Uniformly P R := by
  intro η h
  obtain ⟨E,hE,g⟩ := b (η/2) (by positivity)
  have e : 0 < E := zero_lt_one.trans_le hE
  have h' : 0 < η/2/E := by positivity
  obtain ⟨D,hD,f⟩ := a _ h'
  refine ⟨E*D,one_le_mul_of_one_le_of_one_le hE hD,fun i => ?_⟩
  have t := (f i).trans (g i) e.le h'.le (by positivity)
  rwa [mul_div_cancel₀ _ e.ne',add_halves] at t

theorem Uniformly.map (a : Uniformly P Q) {g : ι → X → Y} (hg : ∀ i, Measurable (g i)) :
    Uniformly (fun i => (P i).map (g i)) (fun i => (Q i).map (g i)) := by
  intro η h
  obtain ⟨D,hD,f⟩ := a _ h
  exact ⟨D,hD,fun i => (f i).map (hg i)⟩

theorem Uniformly.independent (a : Uniformly P Q) (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (ν i)] :
    Uniformly (fun i => (P i).prod (ν i)) (fun i => (Q i).prod (ν i)) := by
  intro η h
  obtain ⟨D,hD,f⟩ := a _ h
  exact ⟨D,hD,fun i => (f i).independent (ν i)⟩

theorem Uniformly.kernel (a : Uniformly P Q) (κ : ι → Kernel X Y)
    [∀ i, IsMarkovKernel (κ i)] :
    Uniformly (fun i => (P i).bind (κ i)) (fun i => (Q i).bind (κ i)) := by
  intro η h
  obtain ⟨D,hD,f⟩ := a _ h
  exact ⟨D,hD,fun i => (f i).kernel (κ i)⟩

theorem Uniformly.small [∀ i, IsFiniteMeasure (P i)] (a : Uniformly P Q)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i A, MeasurableSet A → (P i).real A ≤ δ → (Q i).real A < η := by
  obtain ⟨D,hD,f⟩ := a (η/3) (by positivity)
  have d := zero_lt_one.trans_le hD
  refine ⟨η/3/D,by positivity,fun i A hA hp => ?_⟩
  rw [le_div_iff₀ d] at hp
  exact ((f i).event d.le (by positivity) hA).trans_lt (by linarith)

theorem Uniformly.tendsto_zero [∀ i, IsFiniteMeasure (P i)] (a : Uniformly P Q)
    {A : ι → Set X} (meas : ∀ i, MeasurableSet (A i)) {l : Filter ι}
    (limit : Tendsto (fun i => (P i).real (A i)) l (𝓝 0)) :
    Tendsto (fun i => (Q i).real (A i)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall
    (fun _ => h.trans_le measureReal_nonneg),fun η hη => ?_⟩
  obtain ⟨δ,hδ,step⟩ := a.small hη
  exact (limit.eventually (gt_mem_nhds hδ)).mono fun i hi => step i _ (meas i) hi.le

end MobiusOverlaps.Cuts
