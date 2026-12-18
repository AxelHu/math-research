import SemifieldMarkers.ProgressionExpansion

/-! Evaluation of the centre-dependent polynomial masks by bounded field
monomials. Reducing exponents does not increase their total degree and
does not assume any polynomial dependence of the coefficients on the
centre. -/

namespace SemifieldMarkers.Progressions

open Finset MvPolynomial
open scoped BigOperators

variable {p u : ℕ} [Fact p.Prime]

def trim (p n : ℕ) : ℕ := if n=0 then 0 else (n-1)%(p-1)+1

private theorem prime_step_pos : 0 < p-1 := by
  have hp := (Fact.out : p.Prime).one_lt
  omega

theorem trim_lt (n : ℕ) : trim p n < p := by
  by_cases h : n=0
  · simp [trim,h,(Fact.out : p.Prime).pos]
  · rw [trim,if_neg h]
    have hh := Nat.mod_lt (n-1) (prime_step_pos (p := p))
    omega

omit [Fact (Nat.Prime p)] in
theorem trim_le (n : ℕ) : trim p n ≤ n := by
  by_cases h : n=0
  · simp [trim,h]
  · rw [trim,if_neg h]
    have hh := Nat.mod_le (n-1) (p-1)
    omega

theorem pow_trim (z : ZMod p) (n : ℕ) : z^n=z^(trim p n) := by
  by_cases h : n=0
  · simp [h,trim]
  · have ht : 0 < trim p n := by simp [trim,h]
    by_cases hz : z=0
    · rw [hz,zero_pow h,zero_pow ht.ne']
    · have hD := Nat.mod_add_div (n-1) (p-1)
      have hN : n = trim p n + (p-1)*((n-1)/(p-1)) := by
        rw [trim,if_neg h]
        omega
      conv_lhs => rw [hN]
      rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one hz,one_pow,mul_one]

def BoundedCode (p u D : ℕ) :=
  {g : Fin u → Fin p // (∑ j, (g j).val) ≤ D}

instance {D : ℕ} : Fintype (BoundedCode p u D) := by
  unfold BoundedCode
  infer_instance

def monomialFeature {D : ℕ} (a : BoundedCode p u D) (y : Vec p u) : ZMod p :=
  ∏ j, y j ^ (a.val j).val

private def codeMonomial {D : ℕ} {P : MvPolynomial (Fin u) (ZMod p)}
    (hP : P.totalDegree ≤ D) (e : ↥P.support) : BoundedCode p u D := by
  refine ⟨fun i => ⟨trim p (e.val i),trim_lt _⟩,?_⟩
  refine (sum_le_sum fun j _ => trim_le (p := p) (e.val j)).trans ?_
  simpa [Finsupp.sum_fintype] using (le_totalDegree e.property).trans hP

private theorem monomialFeature_eq {D : ℕ} {P : MvPolynomial (Fin u) (ZMod p)}
    (hP : P.totalDegree ≤ D) (e : ↥P.support) (y : Vec p u) :
    monomialFeature (codeMonomial hP e) y = ∏ i, y i ^ e.val i := by
  unfold monomialFeature
  apply prod_congr rfl
  intro i _
  exact (pow_trim (y i) (e.val i)).symm

/-- Every test polynomial may be chosen independently at each centre:
the coefficient factor changes with the centre, while the bounded
monomials evaluated at the endpoint are common. -/
theorem center_separation {A : Type*} (D : ℕ) (P : A → MvPolynomial (Fin u) (ZMod p))
    (hP : ∀ x, (P x).totalDegree ≤ D) :
    ∃ coeff : A → BoundedCode p u D → ZMod p,
      ∀ x y, eval y (P x) = ∑ a, coeff x a * monomialFeature a y := by
  classical
  refine ⟨fun x a => ∑ e : ↥(P x).support,
    if codeMonomial (hP x) e = a then (P x).coeff e.val else 0,?_⟩
  intro x y
  rw [eval_eq']
  have hS := Finset.sum_subtype (F := inferInstanceAs (Fintype ↥(P x).support)) (s := (P x).support) (fun _ => Iff.rfl)
    (fun e => (P x).coeff e * ∏ i, y i ^ e i)
  rw [hS]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (BoundedCode p u D))) (t := univ)]
  apply sum_congr rfl
  intro e _
  simp_rw [ite_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_univ _),monomialFeature_eq]

end SemifieldMarkers.Progressions
