import MultiplicativeConvolutions.SparseCalendarGroups
import Mathlib.Probability.ProductMeasure

/-! Reading disjoint slots from the original infinite IID calendar
does give the independent finite product block law used in the
empty-group probability bound. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarBlocksLaw
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.SparseCalendarGroups

variable {A I J : Type*} [Fintype I] [Fintype J] [MeasurableSpace A]

theorem iid_read_injective (μ : Measure A) [IsProbabilityMeasure μ]
    (slot : I→ℕ) (hSlot : Function.Injective slot) :
    (Measure.infinitePi (fun _ : ℕ=>μ)).map (fun (x : ℕ→A) i=>x (slot i)) =
      Measure.pi (fun _ : I=>μ) := by
  classical
  symm
  apply Measure.pi_eq
  intro T hT
  let D (n : ℕ) := ⋃ i : I,if slot i=n then T i else ∅
  let K := Finset.univ.image slot
  have HD (i : I) : D (slot i)=T i := by
    ext a
    simp only [D,Set.mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      by_cases h : slot j=slot i
      · have E := hSlot h
        subst j
        simpa using hj
      · simp [h] at hj
    · intro h
      exact ⟨i,by simpa using h⟩
  have hD (n : ℕ) : MeasurableSet (D n) := by
    apply MeasurableSet.iUnion
    intro i
    split
    · exact hT i
    · exact MeasurableSet.empty
  have E : (fun (x : ℕ→A) i=>x (slot i)) ⁻¹' (Set.univ.pi T)=(K:Set ℕ).pi D := by
    ext x
    constructor
    · intro hx n hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
      rw [HD]
      exact hx i (Set.mem_univ _)
    · intro hx i _
      have H := hx (slot i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rwa [HD] at H
  have hMeas : Measurable (fun (x : ℕ→A) i=>x (slot i)) :=
    measurable_pi_lambda _ (fun i=>measurable_pi_apply (slot i))
  rw [Measure.map_apply hMeas (MeasurableSet.univ_pi hT),E,infinitePi_pi _ (fun n _=>hD n)]
  rw [show K=Finset.univ.image slot from rfl,Finset.prod_image (fun i _ j _ h=>hSlot h)]
  exact Finset.prod_congr rfl (fun i _=>congrArg μ (HD i))

theorem iid_blocks_of_disjoint_slots (μ : Measure A) [IsProbabilityMeasure μ]
    (slot : I×J→ℕ) (hSlot : Function.Injective slot) :
    (Measure.infinitePi (fun _ : ℕ=>μ)).map (fun (x : ℕ→A) i j=>x (slot (i,j))) =
      Measure.pi (fun _ : I=>Measure.pi (fun _ : J=>μ)) := by
  let e : MeasurableEquiv (I×J→A) (I→J→A) := MeasurableEquiv.curry I J A
  have H := Measure.infinitePi_map_curry (fun (_ : I) (_ : J)=>μ)
  simp only [Measure.infinitePi_eq_pi] at H
  have HW := iid_read_injective μ slot hSlot
  calc
    _ = ((Measure.infinitePi (fun _ : ℕ=>μ)).map (fun (x : ℕ→A) i=>x (slot i))).map e := by
      rw [Measure.map_map e.measurable (measurable_pi_lambda _ (fun i=>measurable_pi_apply (slot i)))]
      rfl
    _ = _ := by rw [HW]; exact H

end MultiplicativeConvolutions.CalendarBlocksLaw
