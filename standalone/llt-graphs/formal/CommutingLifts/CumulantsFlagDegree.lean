module
public import CommutingLifts.CumulantsOneRow

/-!
# The internal shift and homogeneous representatives of the cut filtration
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Cochains Coordinate.PowerBox
open scoped Classical

variable {s k n N : ℕ} {I K : Type*} [LinearOrder I] [Fintype I]
    [CommRing K] [IsDomain K] (F : System K s I)
attribute [local instance] ChainWeight.partType ChainWeight.cellType

attribute [local instance] slots projective

variable (i : I)


open Degree MvPolynomial
variable (w : Part s → I → ℕ) (p q : ℕ)

omit [Fintype I] [IsDomain K] in
theorem single_pure (u : I → ℕ) (j : I) :
    Degree.Pure (K := K) (s := s) u (u j) (Pi.single j 1) := by
  intro l
  by_cases hl : l = j
  · subst l
    rw [Pi.single_eq_same,project (isHomogeneous_one _ _),add_zero,ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne hl,map_zero]

omit [IsDomain K] in
theorem form_component (a : Forms K s I) (j : I) :
    sectionForm (w ⊤) p q a (Pi.single j 1) = slice p (w ⊤ j+q) (a (Pi.single j 1)) :=
  on_pure p q a (single_pure _ j)

omit [IsDomain K] in
theorem filtered_components (S : Set I) {a : Forms K s I}
    (ha : ∀ j, j ∉ S → a (Pi.single j 1) = 0) :
    Submodule.Quotient.mk (sectionForm (w ⊤) p q a) ∈ F.filtration S := by
  refine ⟨_,?_,rfl⟩
  intro j hj
  rw [form_component,ha j hj,map_zero]

omit [IsDomain K] in
theorem generator_component (r : Pol K s) :
    sectionForm (w ⊤) p q (leadForm i r) = leadForm i (slice p (w ⊤ i+q) r) := by
  apply LinearMap.ext
  intro x
  have hx : ∑ j, x j • Pi.single j (1 : Pol K s) = x := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  rw [← hx,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,form_component,leadForm_at,leadForm_at]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right h,ite_eq_right h,map_zero]

omit [IsDomain K] in
theorem generator_grade {r : Pol K s} (hr : r.IsHomogeneous n) :
    F.HasDegree w (w ⊤ i) n (F.generator i r) := by
  refine ⟨leadForm i r,?_,rfl⟩
  rw [generator_component,project hr,ite_eq_left rfl]

/-- The n-th polynomial degree of the graph ring contributes to
top degree d precisely with d + n + s = H. -/
theorem layer_degree (h : F.Graded w) {r : Pol K s} (hr : r.IsHomogeneous n) (d : ℕ)
    (x : F.Top w d) (hne : d+n+s ≠ w ⊤ i) :
    F.presentation (F.generator i r) (F.intoTotal w d h x) = 0 :=
  (F.homogeneous_iff w _ _ h _).mp (F.generator_grade i w hr) d hne x

theorem high_in_ideal (h : F.Graded w) {r : Pol K s} (hr : r.IsHomogeneous n)
    (hh : w ⊤ i < n+s) : r ∈ F.cutIdeal i := by
  have he := F.grade_outside w _ _ h _ (F.generator_grade i w hr) hh
  rw [← F.leading_kernel,LinearMap.mem_ker,leadingMap,LinearMap.comp_apply,he,map_zero]

variable (h : F.Graded w)
include h in
theorem filtered_lift (S : Set I) (z : F.Presented)
    (hz : z ∈ F.filtration S) (hd : F.HasDegree w p q z) :
    ∃ a : Forms K s I, (∀ j, j ∉ S → a (Pi.single j 1) = 0) ∧
      sectionForm (w ⊤) p q a = a ∧ Submodule.Quotient.mk a = z := by
  obtain ⟨a,ha,rfl⟩ := hz
  refine ⟨_,?_,section_twice _ _ _ a,F.presentation.injective ?_⟩
  · intro j hj
    rw [form_component,ha j hj,map_zero]
  · apply F.forms_ext w h
    intro d x
    rw [F.presentation_mk,F.pairCuts_degree]
    split
    · rfl
    · exact ((F.homogeneous_iff w p q h _).mp hd d (by assumption) x).symm

end Restrictions.System

end Cumulants

end
end CommutingLifts
