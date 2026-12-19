import SemifieldMarkers.ElementaryEndgame
import SemifieldMarkers.FiniteDifferences
import Mathlib.FieldTheory.Finite.Trace

namespace SemifieldMarkers.TraceCharacter

open Finset MvPolynomial
open scoped BigOperators Classical

section Coordinates

variable {f : Type*} [Field f] [Fintype f]

noncomputable def dotAdd {t : ℕ} (a : Fin t → f) : (Fin t → f) →+ f where
  toFun x := ∑ i, a i*x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]

omit [Fintype f] in
theorem dotAdd_apply {t : ℕ} (a x : Fin t → f) : dotAdd a x=∑ i,a i*x i := rfl

omit [Fintype f] in
theorem dotAdd_surj {t : ℕ} (a : Fin t → f) (ha : a ≠ 0) : Function.Surjective (dotAdd a) := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    apply ha
    funext i
    exact h i
  intro z
  refine ⟨fun j => if j=i then z/a i else 0,?_⟩
  rw [dotAdd_apply]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [mul_comm,div_mul_cancel₀ _ hi]

theorem exists_nonzero_addChar : ∃ ψ : AddChar f ℂ, ψ ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (show (1:f) ≠ 0 from one_ne_zero)
  exact ⟨ψ,fun h => hψ (by simp [h])⟩

/-- Every product character is a prime-field character applied to a
unique linear functional. Uses only character cardinality and
surjectivity of a nonzero one-row matrix. -/
theorem coordinates_of_character {t : ℕ} (ψ : AddChar f ℂ) (hψ : ψ ≠ 0)
    (χ : AddChar (Fin t → f) ℂ) (hχ : χ ≠ 0) :
    ∃ a : Fin t → f, a≠0 ∧ ∀ x, χ x=ψ (∑ i,a i*x i) := by
  let F (a : Fin t → f) : AddChar (Fin t → f) ℂ :=
    ψ.compAddMonoidHom (dotAdd a)
  have hF : Function.Injective F := by
    intro a b h
    by_contra hDiff
    have hd : a-b≠0 := sub_ne_zero.mpr hDiff
    apply hψ
    ext z
    obtain ⟨x,hx⟩ := dotAdd_surj (a-b) hd z
    have he := congrArg (fun φ : AddChar (Fin t → f) ℂ => φ x) h
    change ψ (dotAdd a x) = ψ (dotAdd b x) at he
    have hadd : dotAdd (a-b) x = dotAdd a x-dotAdd b x := by
      simp only [dotAdd_apply,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [← hx,hadd,ψ.map_sub_eq_div,he,AddChar.zero_apply]
    apply div_self
    intro hz
    have hn := ψ.norm_apply (dotAdd b x)
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  have hSurj := ((Fintype.bijective_iff_injective_and_card F).2 ⟨hF,by simp⟩).2
  obtain ⟨a,ha⟩ := hSurj χ
  refine ⟨a,?_,?_⟩
  · rintro rfl
    apply hχ
    rw [← ha]
    ext x
    change ψ (dotAdd 0 x) = _
    simp [dotAdd_apply]
  · intro x
    rw [← ha]
    change ψ (dotAdd a x) = _
    rw [dotAdd_apply]

end Coordinates
section Trace
variable {f k : Type*} [Field f] [Field k] [Fintype f] [Fintype k] [Algebra f k]

theorem actual_trace_surj [FiniteDimensional f k] : Function.Surjective (Algebra.trace f k) := by
  obtain ⟨x,hx⟩ : ∃ x, Algebra.trace f k x ≠ 0 := by
    have hh := (traceForm_nondegenerate f k).1 (1:k)
    simp only [Algebra.traceForm_apply,one_mul] at hh
    by_contra! h
    exact one_ne_zero (hh h)
  intro z
  refine ⟨(z/(Algebra.trace f k x)) • x,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]

omit [Fintype f] [Fintype k] in
theorem compose_trace_nonzero (tr : k →ₗ[f] f) (ht : Function.Surjective tr)
    (ψ : AddChar f ℂ) (hψ : ψ ≠ 0) : ψ.compAddMonoidHom tr.toAddMonoidHom ≠ 0 := by
  intro hz
  apply hψ
  ext z
  obtain ⟨x,rfl⟩ := ht z
  exact congrArg (fun φ : AddChar k ℂ => φ x) hz

omit [Fintype f] [Fintype k] in
theorem trace_polynomial_combination {t n : ℕ}
    (tr : k →ₗ[f] f) (a : Fin t → f) (P : Fin t → MvPolynomial (Fin n) k)
    (x : Fin n → k) :
    ∑ i, a i * tr (eval x (P i)) =
      tr (eval x (∑ i, C (algebraMap f k (a i))*P i)) := by
  simp only [map_sum,map_mul,eval_C,← Algebra.smul_def,map_smul,smul_eq_mul]

end Trace

section TracePairs

open SemifieldMarkers.FiniteDifferences SemifieldMarkers.ElementaryEndgame

variable {f k : Type*} [Field f] [Field k] [Fintype f] [Fintype k] [Algebra f k]

noncomputable def affinePoly {n m : ℕ} (A : Matrix (Fin n) (Fin m) k)
    (b : Fin n → k) (i : Fin n) : MvPolynomial (Fin m) k :=
  C (b i) + ∑ j, C (A i j)*X j

omit [Fintype f] [Fintype k] in
theorem affinePoly_eval {n m : ℕ} (A : Matrix (Fin n) (Fin m) k)
    (b : Fin n → k) (y : Fin m → k) (i : Fin n) :
    eval y (affinePoly A b i) = (b+A.mulVec y) i := by
  simp only [affinePoly,map_add,eval_C,map_sum,map_mul,eval_X,Pi.add_apply,Matrix.mulVec,dotProduct]

omit [Fintype f] [Fintype k] in
theorem affinePoly_degree {n m : ℕ} (A : Matrix (Fin n) (Fin m) k)
    (b : Fin n → k) (i : Fin n) : (affinePoly A b i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le (by simp)
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

noncomputable def affinePullback {n m : ℕ} (A : Matrix (Fin n) (Fin m) k)
    (b : Fin n → k) (P : MvPolynomial (Fin n) k) : MvPolynomial (Fin m) k :=
  bind₁ (affinePoly A b) P

omit [Fintype f] [Fintype k] in
theorem affinePullback_eval {n m : ℕ} (A : Matrix (Fin n) (Fin m) k)
    (b : Fin n → k) (P : MvPolynomial (Fin n) k) (y : Fin m → k) :
    eval y (affinePullback A b P) = eval (b+A.mulVec y) P := by
  unfold affinePullback eval
  rw [eval₂Hom_bind₁]
  have h : (fun i => eval y (affinePoly A b i)) = b+A.mulVec y := funext (affinePoly_eval A b y)
  rw [show (fun i => (eval₂Hom (RingHom.id k) y) (affinePoly A b i)) = b+A.mulVec y from h]

omit [Fintype f] [Fintype k] in
theorem affinePullback_degree {n m : ℕ} (A : Matrix (Fin n) (Fin m) k)
    (b : Fin n → k) (P : MvPolynomial (Fin n) k) :
    (affinePullback A b P).totalDegree ≤ P.totalDegree := by
  classical
  unfold affinePullback
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  have h : (∑ i ∈ e.support, (affinePoly A b i ^ e i).totalDegree) ≤ ∑ i ∈ e.support, e i :=
    sum_le_sum (fun i _ => (totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (e i) (affinePoly_degree A b i)))
  exact h.trans (le_totalDegree he)

noncomputable def polyCombination {t n : ℕ} (a : Fin t → f)
    (P : Fin t → MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  ∑ i, C (algebraMap f k (a i))*P i

omit [Fintype f] [Fintype k] in
theorem polyCombination_degree {t n d : ℕ} (a : Fin t → f)
    (P : Fin t → MvPolynomial (Fin n) k) (h : ∀ i, (P i).totalDegree ≤ d) :
    (polyCombination a P).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using (h i))

omit [Fintype k] in
/-- A nontrivial vector-valued character has an exact induced
single polynomial and coefficient-field character, without an
assumption on which coordinate is nonzero. -/
theorem trace_filter_character {t n : ℕ} (χ : AddChar (Fin t → f) ℂ) (hχ : χ≠0)
    (tr : k →ₗ[f] f) (htr : Function.Surjective tr)
    (P : Fin t → MvPolynomial (Fin n) k) :
    ∃ a : Fin t → f, ∃ ψ : AddChar k ℂ, a≠0 ∧ ψ≠0 ∧
      ∀ x : Fin n → k, χ (fun i => tr (eval x (P i))) = ψ (eval x (polyCombination a P)) := by
  obtain ⟨φ,hφ⟩ := exists_nonzero_addChar (f := f)
  obtain ⟨a,ha,hχφ⟩ := coordinates_of_character φ hφ χ hχ
  refine ⟨a,φ.compAddMonoidHom tr.toAddMonoidHom,ha,compose_trace_nonzero tr htr φ hφ,?_⟩
  intro x
  rw [hχφ,trace_polynomial_combination tr a P]
  rfl

/-- A genuine nonconstant phase difference through affine
midpoints has the uniform power saving used in the finite
second-moment mixing argument. -/
theorem polynomial_pair_correlation {m n d : ℕ} (hm : 0 < m)
    (P : MvPolynomial (Fin n) k) (hd : P.totalDegree ≤ d)
    (hq : d < Fintype.card k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ d → (i:k) ≠ 0)
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 0)
    (A₁ A₂ : Matrix (Fin n) (Fin m) k) (b₁ b₂ : Fin n → k)
    (hDiff : ¬ ∃ c : k, ∀ y : Fin m → k, eval (b₁+A₁.mulVec y) P-eval (b₂+A₂.mulVec y) P=c) :
    ‖∑ y : Fin m → k, ψ (eval (b₁+A₁.mulVec y) P - eval (b₂+A₂.mulVec y) P)‖ ≤
      (Fintype.card (Fin m → k) : ℝ)* (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))) := by
  let F := affinePullback A₁ b₁ P-affinePullback A₂ b₂ P
  have hF : F.totalDegree ≤ d := (totalDegree_sub _ _).trans
    (max_le ((affinePullback_degree A₁ b₁ P).trans hd) ((affinePullback_degree A₂ b₂ P).trans hd))
  have hEval (y : Fin m → k) : eval y F = eval (b₁+A₁.mulVec y) P-eval (b₂+A₂.mulVec y) P := by
    simp only [F,map_sub,affinePullback_eval]
  have hp : 0 < F.totalDegree := by
    by_contra! hh
    have ht := totalDegree_eq_zero_iff_eq_C.mp (by omega : F.totalDegree=0)
    apply hDiff
    refine ⟨F.coeff 0,fun y => (hEval y).symm.trans ?_⟩
    simpa only [eval_C] using (congrArg (eval y) ht)
  let j := F.totalDegree-1
  have hj : F.totalDegree=j+1 := by omega
  simp_rw [← hEval]
  refine (multiv_polynomial_sum_le hm ψ hψ F hj (by omega)
    (fun i hi hil => hchar i hi (by omega))).trans ?_
  exact mul_le_mul_of_nonneg_left (uniform_diffLoss (by exact_mod_cast Fintype.card_pos) (by omega))
    (Nat.cast_nonneg _)

end TracePairs

end SemifieldMarkers.TraceCharacter
