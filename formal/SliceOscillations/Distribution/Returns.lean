import SliceOscillations.Transfer.Positive
import Mathlib.Dynamics.Ergodic.Ergodic

/-! A negative integral forces a positive-measure set where every forward
partial sum is nonpositive. Ergodicity makes almost every orbit reach
such a point after a finite initial segment. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Returns

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Transfer.Positive Averages.Envelope Averages.Forward

variable {X : Type*}

def action (T : X → X) : Family X := fun n =>
  { toFun := fun g x => g (T^[n] x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def sums (T : X → X) (g : X → ℝ) (x : X) (n : ℕ) :=
  ∑ j ∈ Finset.range n, g (T^[j] x)

def above (T : X → X) (g : X → ℝ) :=
  ⋃ n, event (track (action T) g) 0 n

theorem nonpositive {T : X → X} {g : X → ℝ} {x : X} (h : x ∉ above T g) (n : ℕ) :
    sums T g x n ≤ 0 := by
  have a : peak (track (action T) g) 0 n x ≤ 0 :=
    le_of_not_gt (fun u => h (mem_iUnion.mpr ⟨n,u⟩))
  have b := (contains (r := track (action T) g) (t := 0) (le_refl n) x).trans a
  rw [totals,Finset.sum_apply] at b
  exact b

variable [MeasurableSpace X] {μ : Measure X} {T : X → X} {g : X → ℝ}

theorem power (mp : MeasurePreserving T μ μ) (n : ℕ) : MeasurePreserving T^[n] μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact ih.comp mp

theorem conservative (mp : MeasurePreserving T μ μ) : Conservative μ (action T) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun n _ _ h x => h (T^[n] x),
    fun n _ m => m.comp (power mp n).measurable,
    fun n _ _ i => (power mp n).integrable_comp_of_integrable i,?_⟩
  intro g m _
  change (∫ x, g (T x) ∂μ) = _
  rw [← integral_map mp.measurable.aemeasurable m.aestronglyMeasurable,mp.map_eq]

theorem measurable_event (mp : MeasurePreserving T μ μ) (m : Measurable g) (n : ℕ) :
    MeasurableSet (event (track (action T) g) 0 n) :=
  measurableSet_lt measurable_const (Transfer.Positive.measurable (conservative mp) m n)

theorem integral_nonnegative (mp : MeasurePreserving T μ μ) (m : Measurable g)
    (i : Integrable g μ) : 0 ≤ ∫ x in above T g, g x ∂μ := by
  have h := tendsto_setIntegral_of_monotone (measurable_event mp m)
    (Averages.Envelope.monotone (track (action T) g) 0) i.integrableOn
  exact ge_of_tendsto' h (hopf (conservative mp) m i)

variable [IsFiniteMeasure μ]

theorem hit (er : Ergodic T μ) {A : Set X} (m : MeasurableSet A)
    (p : ¬ (A =ᵐ[μ] univ)) : ∀ᵐ x ∂μ, ∃ n, T^[n] x ∉ A := by
  let U := ⋃ n : ℕ, T^[n] ⁻¹' Aᶜ
  have mu : MeasurableSet U :=
    MeasurableSet.iUnion fun n => (power er.toMeasurePreserving n).measurable m.compl
  have inc : T ⁻¹' U ⊆ U := by
    intro x h
    obtain ⟨n,a⟩ := mem_iUnion.mp (show T x ∈ U from h)
    exact mem_iUnion.mpr ⟨n+1,a⟩
  have full : U =ᵐ[μ] univ := by
    refine (er.ae_empty_or_univ_of_preimage_ae_le mu.nullMeasurableSet
      (ae_of_all _ fun _ h => inc h)).resolve_left ?_
    intro e
    apply p
    filter_upwards [e] with x hx
    have mem : x ∈ A := by
      by_contra ne
      have q : x ∈ U := mem_iUnion.mpr ⟨0,ne⟩
      exact Eq.mp hx q
    exact propext ⟨fun _ => mem_univ x,fun _ => mem⟩
  filter_upwards [full] with x hx
  have mem : x ∈ U := Eq.mpr hx (mem_univ x)
  exact mem_iUnion.mp mem

theorem negative (er : Ergodic T μ) (m : Measurable g) (i : Integrable g μ)
    (p : (∫ x, g x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, ∀ n, sums T g (T^[k] x) n ≤ 0 := by
  have mp := er.toMeasurePreserving
  have ne : ¬ (above T g =ᵐ[μ] univ) := by
    intro e
    have h := integral_nonnegative mp m i
    rw [setIntegral_congr_set e,setIntegral_univ] at h
    exact p.not_ge h
  filter_upwards [hit er (MeasurableSet.iUnion (measurable_event mp m)) ne] with x h
  obtain ⟨k,b⟩ := h
  exact ⟨k,nonpositive b⟩

end SliceOscillations.Distribution.Returns
