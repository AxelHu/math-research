import MultiplicativeConvolutions.CalendarConditionalExpectation
import Mathlib.Probability.Kernel.CondDistrib

/-! The regular conditional law of the original infinite path given
its entire calendar agrees on every finite word with the actual
compatible product of original letter weights. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarConditionalPathLaw

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.IndependentStoppedTails
open MultiplicativeConvolutions.CalendarPrefixConditioning
open MultiplicativeConvolutions.ActualCalendarPosterior
open MultiplicativeConvolutions.CalendarConditionalExpectation
open scoped Classical ENNReal BigOperators
variable {m n : ℕ} [NeZero m] {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L]

def posteriorKernel (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L) :
    Kernel (ℕ→L) (ℕ→Fin m) := condDistrib id (calendar g) (law μ)

instance posteriorKernel_markov (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L) :
    IsMarkovKernel (posteriorKernel μ g) := inferInstanceAs (IsMarkovKernel (condDistrib id (calendar g) (law μ)))

theorem posteriorKernel_word_mass_real (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L)
    (w : Fin n→Fin m) :
    (fun x=>(posteriorKernel μ g (calendar g x)).real (cell w)) =ᵐ[law μ]
      (prefixEvent g (fun i=>g (w i))).indicator
        (fun _=>(∏ i,μ {w i}/letterLabelMass μ g (w i)).toReal) := by
  have h := condDistrib_ae_eq_condExp (μ:=law μ) (X:=calendar g) (Y:=id)
    (measurable_calendar g) measurable_id (measurable_cell w)
  exact h.trans (actual_calendar_condExp_word μ g w)

def labelFiber (g : Fin m→L) (ℓ : L) : Set (Fin m) := g ⁻¹' {ℓ}

def fiberMeasure (μ : Measure (Fin m)) (g : Fin m→L) (ℓ : L) : Measure (Fin m) :=
  if μ (labelFiber g ℓ)=0 then μ
    else (μ (labelFiber g ℓ))⁻¹ • μ.restrict (labelFiber g ℓ)

instance fiberMeasure_probability (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L) (ℓ : L) :
    IsProbabilityMeasure (fiberMeasure μ g ℓ) := by
  constructor
  unfold fiberMeasure
  split
  · exact measure_univ
  next h =>
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

omit [NeZero m] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem fiberMeasure_singleton (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L)
    (hμ : ∀ j,0<μ {j}) (a w : Fin m) :
    fiberMeasure μ g (g a) {w} =
      if g w=g a then μ {w}/letterLabelMass μ g w else 0 := by
  have hsub : ({a} : Set (Fin m)) ⊆ labelFiber g (g a) := by simp [labelFiber]
  have hpos : 0<μ (labelFiber g (g a)) := (hμ a).trans_le (measure_mono hsub)
  rw [fiberMeasure,if_neg hpos.ne',Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton _)]
  by_cases ha : g w=g a
  · have he : ({w} : Set (Fin m))∩labelFiber g (g a)={w} := by
      simp [labelFiber,ha]
    rw [if_pos ha,he,letterLabelMass,ha]
    rw [div_eq_mul_inv,mul_comm]; rfl
  · have he : ({w} : Set (Fin m))∩labelFiber g (g a)=∅ := by
      simp [labelFiber,ha]
    simp [ha,he]

def conditionalProduct (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L)
    (ω : ℕ→L) : Measure (ℕ→Fin m) :=
  Measure.infinitePi fun i=>fiberMeasure μ g (ω i)

instance conditionalProduct_probability (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L)
    (ω : ℕ→L) : IsProbabilityMeasure (conditionalProduct μ g ω) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun i=>fiberMeasure μ g (ω i)))

omit [NeZero m] in
theorem product_cell_general (ν : ℕ→Measure (Fin m)) [∀ k,IsProbabilityMeasure (ν k)]
    (w : Fin n→Fin m) : Measure.infinitePi ν (cell w)=∏ j : Fin n,ν j {w j} := by
  let T (k : ℕ) : Set (Fin m) := if h : k<n then {w ⟨k,h⟩} else Set.univ
  have hT : cell w=(Finset.range n : Set ℕ).pi T := by
    ext x
    rw [mem_cell_iff,Set.mem_pi]
    constructor
    · intro h k hk
      have hkn := Finset.mem_range.mp hk
      simp only [T,dif_pos hkn,Set.mem_singleton_iff]
      exact h ⟨k,hkn⟩
    · intro h k
      have hh := h k (Finset.mem_range.mpr k.isLt)
      simpa only [T,dif_pos k.isLt,Set.mem_singleton_iff] using hh
  rw [hT,Measure.infinitePi_pi _ fun k _=>(Set.to_countable (T k)).measurableSet]
  rw [←Fin.prod_univ_eq_prod_range (fun k=>ν k (T k)) n]
  exact Finset.prod_congr rfl fun j _=>by simp only [T,dif_pos j.isLt]

omit [NeZero m] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem conditionalProduct_cell (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L)
    (hμ : ∀ j,0<μ {j}) (w : Fin n→Fin m) (x : ℕ→Fin m) :
    conditionalProduct μ g (calendar g x) (cell w) =
      (prefixEvent g (fun i=>g (w i))).indicator
        (fun _=>(∏ i,μ {w i}/letterLabelMass μ g (w i))) x := by
  rw [conditionalProduct,product_cell_general]
  simp_rw [calendar,fiberMeasure_singleton μ g hμ]
  by_cases h : x∈prefixEvent g (fun i=>g (w i))
  · rw [Set.indicator_of_mem h]
    exact Finset.prod_congr rfl fun i _=>if_pos (h i).symm
  · rw [Set.indicator_of_notMem h]
    change ¬∀ i : Fin n,g (x i)=g (w i) at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (Ne.symm hi))

theorem posteriorKernel_all_prefixes (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L)
    (hμ : ∀ j,0<μ {j}) :
    ∀ᵐ x ∂law μ, ∀ n : ℕ,∀ w : Fin n→Fin m,
      posteriorKernel μ g (calendar g x) (cell w) =
        conditionalProduct μ g (calendar g x) (cell w) := by
  simp only [ae_all_iff]
  intro n w
  filter_upwards [posteriorKernel_word_mass_real μ g w] with x hx
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [conditionalProduct_cell μ g hμ w x]
  by_cases h : x∈prefixEvent g (fun i=>g (w i))
  · simpa only [Set.indicator_of_mem h,measureReal_def] using hx
  · simpa only [Set.indicator_of_notMem h,measureReal_def,ENNReal.toReal_zero] using hx

end MultiplicativeConvolutions.CalendarConditionalPathLaw
