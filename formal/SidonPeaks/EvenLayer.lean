import SidonPeaks.Evaluation
import SidonPeaks.FieldTower

/-! The two-evaluation Sidon construction. Here the common scalar is a
consequence of the field intersection, not an extra hypothesis on the
four evaluations. -/

namespace SidonPeaks.EvenLayer

open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

noncomputable def label (a β : E) (P : K[X]) : E := aeval β P / aeval a P

lemma aeval_in_subfield (S : Subfield E) (hK : (algebraMap K E).fieldRange ≤ S)
    {x : E} (hx : x ∈ S) (P : K[X]) : aeval x P ∈ S := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial n r =>
    rw [aeval_monomial]
    exact S.mul_mem (hK (RingHom.mem_fieldRange_self _ _)) (S.pow_mem hx n)

lemma eval_cubic_ne_zero {β : E} (hb : (minpoly K β).natDegree=3)
    {P : K[X]} (hP : P.Monic) (hd : P.natDegree=2) : aeval β P ≠ 0 := by
  intro e
  have h := natDegree_le_of_dvd (minpoly.dvd K β e) hP.ne_zero
  omega

lemma eval_quad_ne_zero {a : E} (ha : (minpoly K a).natDegree=2)
    {P : K[X]} (hP : P.Monic) (hd : P.natDegree=2) (he : P ≠ minpoly K a) :
    aeval a P ≠ 0 := by
  intro e
  have hm : (minpoly K a).Monic := minpoly.monic (minpoly.ne_zero_iff.mp (by
    intro hz; simp [hz] at ha))
  exact he (eq_of_monic_of_dvd_of_natDegree_le hm hP (minpoly.dvd K a e) (by omega))

/-- Two-evaluation products uniquely identify the pair of quadratic
polynomials, including pairs with a repeated polynomial. -/
theorem sidon_labels (S T : Subfield E) (hK : S⊓T=(algebraMap K E).fieldRange)
    {a β : E} (hS : β ∈ S) (hT : a ∈ T)
    (ha : (minpoly K a).natDegree=2) (hb : (minpoly K β).natDegree=3)
    {P R U V : K[X]} (hp : P.Monic) (hr : R.Monic) (hu : U.Monic) (hv : V.Monic)
    (hi : Irreducible P)
    (dp : P.natDegree=2) (dr : R.natDegree=2) (du : U.natDegree=2) (dv : V.natDegree=2)
    (ep : P ≠ minpoly K a) (er : R ≠ minpoly K a) (eu : U ≠ minpoly K a) (ev : V ≠ minpoly K a)
    (eq : label a β P * label a β R = label a β U * label a β V) :
    (P=U ∧ R=V) ∨ (P=V ∧ R=U) := by
  have L : (algebraMap K E).fieldRange ≤ S := hK ▸ inf_le_left
  have Q : (algebraMap K E).fieldRange ≤ T := hK ▸ inf_le_right
  have pₐ := eval_quad_ne_zero ha hp dp ep
  have rₐ := eval_quad_ne_zero ha hr dr er
  have uₐ := eval_quad_ne_zero ha hu du eu
  have vₐ := eval_quad_ne_zero ha hv dv ev
  have uβ := eval_cubic_ne_zero hb hu du
  have vβ := eval_cubic_ne_zero hb hv dv
  have nz₁ : aeval β (U*V) ≠ 0 := by rw [map_mul]; exact mul_ne_zero uβ vβ
  have nz₂ : aeval a (U*V) ≠ 0 := by rw [map_mul]; exact mul_ne_zero uₐ vₐ
  have e : aeval β (P*R) / aeval β (U*V) = aeval a (P*R) / aeval a (U*V) := by
    unfold label at eq
    rw [←mul_div_mul_comm,←mul_div_mul_comm] at eq
    rw [←map_mul,←map_mul,←map_mul,←map_mul] at eq
    have nz₃ : aeval a (P*R) ≠ 0 := by rw [map_mul]; exact mul_ne_zero pₐ rₐ
    exact (div_eq_div_iff nz₁ nz₂).2 ((div_eq_div_iff nz₃ nz₂).1 eq |>.trans (mul_comm _ _))
  have hS' := S.div_mem (aeval_in_subfield S L hS (P*R)) (aeval_in_subfield S L hS (U*V))
  have hT' := T.div_mem (aeval_in_subfield T Q hT (P*R)) (aeval_in_subfield T Q hT (U*V))
  have both : aeval β (P*R) / aeval β (U*V) ∈ S⊓T := ⟨hS',e.symm ▸ hT'⟩
  rw [hK] at both
  obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp both
  apply quadratic_sidon ha hb hp hr hu hv hi dp dr du dv c
  · exact (div_eq_iff nz₁).1 hc.symm
  · exact (div_eq_iff nz₂).1 (e.symm.trans hc.symm)

end SidonPeaks.EvenLayer

namespace SidonPeaks.EvenLayer

open Polynomial FieldTower

variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [CharP E p] [IsAlgClosed E]

private theorem roots_at_stage {m r : ℕ} (hm : m≠0) (hr : r.Prime) :
    letI := (fixed p E m).subtype.toAlgebra
    ∃ x : E, x ∈ fixed p E (m*r) ∧ (minpoly (fixed p E m) x).natDegree=r := by
  letI := (fixed p E m).subtype.toAlgebra
  letI := fixedAlgebra p E m r
  obtain ⟨x,_,hx⟩ := exists_degree_in_prime_stage p E hm hr
  let f : fixed p E (m*r) →ₐ[fixed p E m] E :=
    { (fixed p E (m*r)).subtype with commutes' := fun _ => rfl }
  have e := minpoly.algHom_eq f (fun _ _ h => Subtype.ext h) x
  exact ⟨x.val,x.property,congrArg natDegree e |>.trans hx⟩

/-- The actual even-layer Sidon labels exist at every field-tower stage.
No assertion about their density or overlap with other layers is made. -/
theorem tower_even_layer {n : ℕ} (hn : n≠0) :
    let K := fixed p E (2*n)
    letI := K.subtype.toAlgebra
    ∃ (a β : E), a ∈ fixed p E (4*n) ∧ β ∈ fixed p E (6*n) ∧
      (minpoly K a).natDegree=2 ∧ (minpoly K β).natDegree=3 ∧
      ∀ (P R U V : K[X]), P.Monic → R.Monic → U.Monic → V.Monic →
        Irreducible P → P.natDegree=2 → R.natDegree=2 → U.natDegree=2 → V.natDegree=2 →
        P≠minpoly K a → R≠minpoly K a → U≠minpoly K a → V≠minpoly K a →
        label a β P * label a β R = label a β U * label a β V →
        (P=U ∧ R=V) ∨ (P=V ∧ R=U) := by
  let K := fixed p E (2*n)
  letI := K.subtype.toAlgebra
  obtain ⟨a,ha,da⟩ := roots_at_stage p E (mul_ne_zero (by decide : 2≠0) hn) Nat.prime_two
  obtain ⟨β,hβ,dβ⟩ := roots_at_stage p E (mul_ne_zero (by decide : 2≠0) hn) Nat.prime_three
  rw [show 2*n*2=4*n by ring] at ha
  rw [show 2*n*3=6*n by ring] at hβ
  refine ⟨a,β,ha,hβ,da,dβ,?_⟩
  have hInt : fixed p E (6*n) ⊓ fixed p E (4*n) = (algebraMap K E).fieldRange := by
    rw [inf_fixed,Nat.gcd_mul_right]
    change fixed p E ((Nat.gcd 6 4)*n) = K.subtype.fieldRange
    rw [Subfield.fieldRange_subtype]
    rfl
  intro P R U V hp hr hu hv hi dp dr du dv ep er eu ev eq
  exact sidon_labels _ _ hInt hβ ha da dβ hp hr hu hv hi dp dr du dv ep er eu ev eq

end SidonPeaks.EvenLayer
