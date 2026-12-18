import SemifieldMarkers.TraceCharacter

namespace SemifieldMarkers.FilterReduction

open MvPolynomial Finset Module
open scoped BigOperators Classical

variable {f k : Type*} [Field f] [Field k] [Algebra f k]

def reducedSpace {n : ℕ} (d : ℕ) : Submodule f (MvPolynomial (Fin n) k) where
  carrier := {P | P.totalDegree≤d ∧ P.coeff 0=0}
  zero_mem' := by simp
  add_mem' := by
    rintro P Q ⟨hp,hp0⟩ ⟨hq,hq0⟩
    exact ⟨(totalDegree_add _ _).trans (max_le hp hq),by simp [coeff_add,hp0,hq0]⟩
  smul_mem' := by
    rintro a P ⟨hp,hp0⟩
    exact ⟨(totalDegree_smul_le a P).trans hp,by simp [coeff_smul,hp0]⟩

noncomputable def removeConstant {n : ℕ} (P : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  P-C (P.coeff 0)

theorem removeConstant_mem {n d : ℕ} (P : MvPolynomial (Fin n) k) (hd : P.totalDegree ≤ d) :
    removeConstant P ∈ (reducedSpace d : Submodule f (MvPolynomial (Fin n) k)) := by
  exact ⟨(totalDegree_sub _ _).trans (max_le hd (by simp)),by simp [removeConstant,coeff_sub]⟩

private theorem combo_eq_smul {n : ℕ} (a : f) (P : MvPolynomial (Fin n) k) :
    C (algebraMap f k a)*P = a • P := by
  rw [← MvPolynomial.smul_eq_C_mul,algebraMap_smul]

theorem degree_positive_of_reduced {n d : ℕ} (P : MvPolynomial (Fin n) k)
    (hP : P ∈ (reducedSpace d : Submodule f (MvPolynomial (Fin n) k))) (hp : P≠0) :
    0 < P.totalDegree := by
  by_contra! hh
  apply hp
  have h := totalDegree_eq_zero_iff_eq_C.mp (by omega : P.totalDegree=0)
  exact h.trans (by change C (P.coeff 0)=0; rw [hP.2,map_zero])

/-- Drop constants, take a basis of the finite span, and express
every original coordinate as an affine combination of the new ones.
For any keep set, pulling it back gives exactly the same kept vertices. -/
theorem reduce_trace_filter {n t d : ℕ}
    (tr : k →ₗ[f] f) (P : Fin t → MvPolynomial (Fin n) k)
    (hd : ∀ i, (P i).totalDegree ≤ d) (I : Set (Fin t → f)) :
    ∃ u : ℕ, u ≤ t ∧ ∃ (Q : Fin u → MvPolynomial (Fin n) k) (J : Set (Fin u → f)),
      (∀ j, (Q j).totalDegree≤d) ∧
      (∀ a : Fin u → f, a≠0 → 0 < (TraceCharacter.polyCombination a Q).totalDegree) ∧
      ∀ x : Fin n → k, (fun i => tr (eval x (P i))) ∈ I ↔ (fun j => tr (eval x (Q j))) ∈ J := by
  classical
  let R (i : Fin t) := removeConstant (P i)
  let S := Submodule.span f (Set.range R)
  have hS : S ≤ reducedSpace d := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact removeConstant_mem (P i) (hd i)
  letI : FiniteDimensional f S := FiniteDimensional.span_of_finite f (Set.finite_range R)
  let u := Module.finrank f S
  let e := Module.finBasis f S
  let Q (j : Fin u) : MvPolynomial (Fin n) k := (e j).val
  let P' (i : Fin t) : S := ⟨R i,Submodule.subset_span ⟨i,rfl⟩⟩
  let F (z : Fin u → f) (i : Fin t) := tr (P i |>.coeff 0) + ∑ j, e.repr (P' i) j*z j
  refine ⟨u,?_,Q,F⁻¹' I,?_,?_,?_⟩
  · have h := finrank_span_le_card (R := f) (Set.range R)
    exact h.trans (by simpa only [Set.toFinset_card,Fintype.card_fin] using Fintype.card_range_le R)
  · exact fun j => (hS (e j).property).1
  · intro a ha
    have hQ (j : Fin u) : Q j ∈ reducedSpace d := hS (e j).property
    let v := ∑ j, a j • e j
    have hv : v.val = TraceCharacter.polyCombination a Q := by
      change S.subtype (∑ j, a j • e j) = _
      simp only [map_sum,map_smul,Submodule.subtype_apply,TraceCharacter.polyCombination,Q,combo_eq_smul]
    have hvan : TraceCharacter.polyCombination a Q ≠ 0 := by
      intro h0
      have hvs : v = 0 := Subtype.ext (hv.trans h0)
      apply ha
      funext j
      have h := congrArg (fun x : S => e.repr x j) hvs
      simpa [v,Finset.sum_ite_eq',Basis.repr_self,Finsupp.single_apply] using h
    exact degree_positive_of_reduced _ (by rw [← hv]; exact hS v.property) hvan
  · intro x
    have hG : (fun i => tr (eval x (P i))) = F (fun j => tr (eval x (Q j))) := by
      funext i
      have hP' : (∑ j, e.repr (P' i) j • Q j) = R i := by
        simpa only [map_sum,map_smul,Submodule.subtype_apply,Q,P'] using
          congrArg S.subtype (e.sum_repr (P' i))
      have hP : P i = C (P i |>.coeff 0) + ∑ j, e.repr (P' i) j • Q j := by
        rw [hP']
        unfold R removeConstant
        abel
      conv_lhs => rw [hP]
      simp only [map_add,eval_C,map_sum,F]
      apply congrArg (tr (P i |>.coeff 0) + ·)
      apply Finset.sum_congr rfl
      intro j _
      rw [← combo_eq_smul,map_mul,eval_C,← Algebra.smul_def,map_smul,smul_eq_mul]
    rw [hG]
    rfl

end SemifieldMarkers.FilterReduction
