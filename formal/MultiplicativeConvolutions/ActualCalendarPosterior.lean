import MultiplicativeConvolutions.CalendarPrefixConditioning

/-! Exact conditional weight of any finite original word given the
entire revealed calendar. Compatible weights factor coordinatewise;
zero-mass observations are treated as null, not assigned fake mass. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualCalendarPosterior
open Set Finset MeasureTheory
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.IndependentStoppedTails
open MultiplicativeConvolutions.CalendarPrefixConditioning
open scoped ENNReal Classical

variable {m n : ℕ} {L : Type*} [MeasurableSpace L]

def compatible (g : Fin m→L) (p : Fin n→L) : Finset (Fin n→Fin m) :=
  Finset.univ.filter (fun w=>∀ i,g (w i)=p i)

def compatibleMass (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L) (p : Fin n→L) : ℝ≥0∞ :=
  ∑ w∈compatible g p,law μ (cell w)

def prefixEvent (g : Fin m→L) (p : Fin n→L) : Set (ℕ→Fin m) :=
  {x | ∀ i : Fin n,g (x i)=p i}

omit [MeasurableSpace L] in
theorem prefixEvent_as_union (g : Fin m→L) (p : Fin n→L) (A : Set (ℕ→L)) :
    prefixEvent g p ∩ calendar g ⁻¹' A =
      ⋃ w∈compatible g p,cell w ∩ calendar g ⁻¹' A := by
  ext x
  constructor
  · intro hx
    let w : Fin n→Fin m := fun i=>x i
    have hw : w∈compatible g p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.1⟩
    exact Set.mem_iUnion₂.mpr ⟨w,hw,(mem_cell_iff _ _).mpr (fun _=>rfl),hx.2⟩
  · intro hx
    obtain ⟨w,hw,hxw,hxA⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨fun i=>?_,hxA⟩
    rw [(mem_cell_iff _ _).mp hxw i]
    exact (Finset.mem_filter.mp hw).2 i

theorem actual_prefix_calendar_mass (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (g : Fin m→L) (p : Fin n→L) {A : Set (ℕ→L)} (hA : MeasurableSet A) :
    law μ (prefixEvent g p ∩ calendar g ⁻¹' A)=compatibleMass μ g p*law μ (tailEvent g p A) := by
  rw [prefixEvent_as_union,measure_biUnion_finset]
  · rw [compatibleMass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    have H : (fun i=>g (w i))=p := funext (Finset.mem_filter.mp hw).2
    rw [actual_word_calendar_mass μ g w hA,H]
  · intro a _ b _ h
    exact (cell_family_disjoint h).mono inter_subset_left inter_subset_left
  · intro w _
    exact (measurable_cell w).inter ((measurable_calendar g) hA)

theorem actual_prefix_mass (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (g : Fin m→L) (p : Fin n→L) :
    law μ (prefixEvent g p)=compatibleMass μ g p := by
  simpa [tailEvent] using actual_prefix_calendar_mass μ g p (A:=Set.univ) MeasurableSet.univ

theorem actual_posterior_ratio (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (g : Fin m→L) (w : Fin n→Fin m) {A : Set (ℕ→L)} (hA : MeasurableSet A) :
    let p := fun i=>g (w i)
    law μ (cell w ∩ calendar g ⁻¹' A) =
      (law μ (cell w)/compatibleMass μ g p) * law μ (prefixEvent g p ∩ calendar g ⁻¹' A) := by
  let p : Fin n→L := fun i=>g (w i)
  change law μ (cell w ∩ calendar g ⁻¹' A) =
    _ * law μ (prefixEvent g p ∩ calendar g ⁻¹' A)
  rw [actual_word_calendar_mass μ g w hA,actual_prefix_calendar_mass μ g p hA,←mul_assoc]
  have hB : law μ (cell w)≤compatibleMass μ g p := by
    unfold compatibleMass
    exact Finset.single_le_sum (f:=fun v : Fin n→Fin m=>law μ (cell v)) (fun _ _=>zero_le _)
      (show w∈compatible g p from Finset.mem_filter.mpr ⟨Finset.mem_univ w,fun _=>rfl⟩)
  have ht : compatibleMass μ g p≠⊤ := by
    rw [←actual_prefix_mass]
    exact measure_ne_top _ _
  rw [ENNReal.div_mul_cancel' (fun h=>le_antisymm (h ▸ hB) (zero_le _)) (fun h=>(ht h).elim)]

theorem original_word_mass_prod (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (w : Fin n→Fin m) :
    law μ (cell w)=∏ i,μ {w i} := by
  rw [cell,mass_prependWord_image μ _ MeasurableSet.univ,measure_univ,mul_one,wordMass]
  simpa only [List.map_ofFn] using (List.prod_ofFn (f:=fun i=>μ {w i}))

omit [MeasurableSpace L] in
theorem compatibleMass_prod (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (g : Fin m→L) (p : Fin n→L) :
    compatibleMass μ g p = ∏ i, ∑ a∈Finset.univ.filter (fun a=>g a=p i),μ {a} := by
  have HH : compatible g p=Fintype.piFinset (fun i=>Finset.univ.filter (fun a=>g a=p i)) := by
    ext w
    simp [compatible,Fintype.mem_piFinset]
  simp only [compatibleMass,HH,original_word_mass_prod]
  exact (Finset.prod_univ_sum (fun i : Fin n=>Finset.univ.filter (fun a : Fin m=>g a=p i)) (fun (_ : Fin n) (a : Fin m)=>μ {a})).symm

end MultiplicativeConvolutions.ActualCalendarPosterior
