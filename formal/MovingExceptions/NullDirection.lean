import MovingExceptions.DirectionChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! The chart of codimension eleven really produces null images.
There is no genericity assumption on a coefficient in the chart. -/
namespace MovingExceptions.FourVariables
open Module Set MeasureTheory

noncomputable def observe (a : Rows) (z : Fin 4 → ℝ) (u : Fin 3) :=
  ∑ b, a u b * mon exponents b z

theorem observation_mem (a : Rows) (u : Fin 3) :
    (fun z => observe a z u) ∈ family := by
  have h : (fun z => observe a z u) = ∑ b, a u b • mon exponents b := by
    funext z
    simp [observe,Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self b))

noncomputable def project (p : Parameters) (z : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![z 0, z 1, z 2 + p.2.2 * z 3]

noncomputable def liftPoint (v : Fin 3 → ℝ) : Fin 4 → ℝ := ![v 0,v 1,v 2,0]

theorem factors (p : Parameters) (z : Fin 4 → ℝ) :
    observe (encode p) z = observe (encode p) (liftPoint (project p z)) := by
  funext u
  unfold observe
  simp only [Term,Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro b _
    simp [mon,exponents]
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      rintro ⟨i,d⟩ _
      fin_cases i <;> simp [mon,exponents,Fin.prod_univ_four,x,liftPoint,project]
    · rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,
          ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [mon,exponents,encode,Fin.prod_univ_four,y,liftPoint,project]
      ring

theorem observation_smooth (a : Rows) : Differentiable ℝ (observe a) := by
  unfold observe mon
  apply differentiable_pi.mpr
  intro i
  fun_prop

theorem lift_differentiable : Differentiable ℝ liftPoint := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [liftPoint] <;> fun_prop

theorem chart_null (Z : Set (Fin 4 → ℝ)) (K : Set ℝ) (hk : volume K = 0)
    (hz : ∀ z ∈ Z, z 0 ∈ K) (a : Rows) (ha : a ∈ encode '' good) :
    volume (observe a '' Z) = 0 := by
  obtain ⟨p,_,rfl⟩ := ha
  let S := {v : Fin 3 → ℝ | v 0 ∈ K}
  have hs : volume S = 0 := Measure.pi_eval_preimage_null
    (fun _ : Fin 3 => (volume : Measure ℝ)) (i := 0) hk
  let F := observe (encode p) ∘ liftPoint
  have hf : DifferentiableOn ℝ F S :=
    ((observation_smooth _).comp lift_differentiable).differentiableOn
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf hs)
  rintro _ ⟨z,hz',rfl⟩
  exact ⟨project p z,hz z hz',(factors p z).symm⟩

theorem null_exception_dimension (Z : Set (Fin 4 → ℝ)) (K : Set ℝ)
    (hk : volume K = 0) (hz : ∀ z ∈ Z, z 0 ∈ K) :
    dimH (univ : Set Rows) ≤ dimH {a : Rows | volume (observe a '' Z) = 0} + 11 := by
  rw [← ambient_codimension]
  exact add_le_add_left (dimH_mono fun a ha => chart_null Z K hk hz a ha) _

end MovingExceptions.FourVariables
