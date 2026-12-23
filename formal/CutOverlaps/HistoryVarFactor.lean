import CutOverlaps.HistoryVarWindows
import CutOverlaps.SampledKernel

/-! For a fixed Bernoulli law, delete letters of zero probability
without changing any quotient entropy or its clock. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary

omit [Nonempty A] in
theorem positive_sample (ν : Measure A) [IsProbabilityMeasure ν] :
    ∃ q : Dictionary.Law A, MeasurePreserving q.value q.mass ν := by
  let q := Kernel.sample ν univ
  have h := measurable_of_finite q.value
  refine ⟨q,h,?_⟩
  ext S hS
  rw [Measure.map_apply h hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change q.mass.real (q.value ⁻¹' S) = ν.real S
  rw [←integral_indicator_one (hS.preimage h),←integral_indicator_one hS]
  have eq := Kernel.mean ν univ (by simp) (S.indicator (1:A → ℝ))
  rw [setIntegral_univ,probReal_univ,div_one] at eq
  rw [←eq,integral_fintype Integrable.of_finite,Dictionary.Law.mean]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_eq_mul]
  rfl

variable {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {g : A → B}

omit [Nonempty A] [Nonempty B] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSingletonClass B] [Fintype B] in
theorem paths_map (map : MeasurePreserving g μ ν) :
    MeasurePreserving (fun w : Path A => g ∘ w) (iid μ).μ (iid ν).μ := by
  refine ⟨measurable_pi_lambda _ fun i => map.measurable.comp (measurable_pi_apply i),?_⟩
  have eq := Measure.infinitePi_map_pi (fun _ : ℤ => μ)
    (f := fun _ => g) (fun _ => map.measurable)
  dsimp only at eq
  rw [map.map_eq] at eq
  exact eq

theorem iid_rate (map : MeasurePreserving g μ ν) (f : B → X) :
    (iid μ).rate (f ∘ g) = (iid ν).rate f := by
  apply tendsto_nhds_unique ((iid μ).limit _)
  refine ((iid ν).limit f).congr' (Eventually.of_forall fun n => ?_)
  have eq (x : Path A) : multiply (f ∘ g) n x = multiply f n (g ∘ x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [multiply,multiply,ih]; rfl
  have same : productLabel (f ∘ g) n =
      (productLabel f n).read (paths_map map).measurable := by
    apply Cells.ext
    intro x
    ext y
    change y ∈ _ ↔ g ∘ y ∈ (productLabel f n).atPoint (g ∘ x)
    rw [product_eq,product_eq,eq,eq]
  simp only [Law.cost,same,Tail.pull (paths_map map)]

theorem iid_score (map : MeasurePreserving g μ ν) (a : B → ℝ) (b : B → ℂ)
    (V : Submodule ℝ ℂ) :
    (iid μ).score (a ∘ g) (b ∘ g) V = (iid ν).score a b V := by
  have clock : (iid μ).chi (a ∘ g) = (iid ν).chi a := by
    rw [iid_chi,iid_chi]
    exact Kernel.transfer map (fun i => bits |a i|)
  rw [Law.score,Law.score,clock,←iid_rate map (onQuotient a b V)]
  rfl

end CutOverlaps.History.Sets.Variation
