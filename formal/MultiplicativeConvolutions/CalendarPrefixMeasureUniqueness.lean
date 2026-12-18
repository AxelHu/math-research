import MultiplicativeConvolutions.CalendarConditionalPathLaw

/-! Equality on all true finite prefixes identifies the probability
measure on the original infinite path; no finite truncation of the
calendar is substituted for its regular conditional law. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarPrefixMeasureUniqueness

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.IndependentStoppedTails
open MultiplicativeConvolutions.CalendarPrefixConditioning
open MultiplicativeConvolutions.CalendarConditionalPathLaw
open scoped Classical ENNReal BigOperators

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem eq_of_prefix_cells (P Q : Measure (ℕ→Fin m))
    (h : ∀ n : ℕ, ∀ w : Fin n→Fin m,P (cell w)=Q (cell w))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : P=Q := by
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ=>Fin m))
  · exact generateFrom_measurableCylinders.symm
  · exact isPiSystem_measurableCylinders
  · intro t ht
    obtain ⟨S,T,hT,rfl⟩ := (mem_measurableCylinders t).mp ht
    let N : ℕ := S.sup id+1
    have hN (i : S) : i.val<N := by
      apply Nat.lt_succ_of_le
      exact Finset.le_sup (f:=id) i.property
    let e (w : Fin N→Fin m) (i : S) := w ⟨i.val,hN i⟩
    let W := Finset.univ.filter fun w : Fin N→Fin m=>e w∈T
    have he : cylinder S T=⋃ w∈W,cell w := by
      ext x
      constructor
      · intro hx
        let w (j : Fin N) := x j
        have hW : w∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ w,hx⟩
        exact Set.mem_iUnion₂.mpr ⟨w,hW,(mem_cell_iff _ _).mpr (fun _=>rfl)⟩
      · intro hx
        obtain ⟨w,hw,hwx⟩ := Set.mem_iUnion₂.mp hx
        have hh := (mem_cell_iff _ _).mp hwx
        have H : (fun i : S=>x i)=e w := funext fun i=>hh ⟨i.val,hN i⟩
        change (fun i : S=>x i)∈T
        rw [H]
        exact (Finset.mem_filter.mp hw).2
    have hDis : (W : Set (Fin N→Fin m)).PairwiseDisjoint cell :=
      fun _ _ _ _ hne=>cell_family_disjoint hne
    rw [he,measure_biUnion_finset hDis (fun w _=>measurable_cell w),
      measure_biUnion_finset hDis (fun w _=>measurable_cell w)]
    exact Finset.sum_congr rfl fun w _=>h N w
  · simp

theorem posteriorKernel_eq_conditionalProduct {L : Type*} [MeasurableSpace L]
    [MeasurableSingletonClass L] (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L)
    (hμ : ∀ j,0<μ {j}) :
    ∀ᵐ x ∂law μ, posteriorKernel μ g (calendar g x)=conditionalProduct μ g (calendar g x) := by
  filter_upwards [posteriorKernel_all_prefixes μ g hμ] with x hx
  exact eq_of_prefix_cells _ _ hx

end MultiplicativeConvolutions.CalendarPrefixMeasureUniqueness
