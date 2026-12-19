import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Moving a missing cyclic coefficient interval to the high end
and applying the polynomial root bound. -/

noncomputable section
open Finset Polynomial

namespace TraceSwitching.RootGap

variable {E : Type*} [Field E]

private theorem cyc_pow {N : ℕ} [NeZero N] {x : E} (h : x^N=1) (i j : ZMod N) :
    x^(i+j).val=x^i.val*x^j.val := by
  rw [ZMod.val_add,←pow_add]
  symm
  conv_lhs => rw [←Nat.mod_add_div (i.val+j.val) N]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem shift_sum {N : ℕ} [NeZero N] (a : ZMod N→E) (s : ZMod N)
    (x : E) (hN : x^N=1) :
    (∑ i,a (i-s)*x^i.val)= (∑ i,a i*x^i.val)*x^s.val := by
  rw [sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.addRight s)
  intro i
  change a i*x^i.val*x^s.val=a ((i+s)-s)*x^(i+s).val
  rw [add_sub_cancel_right,cyc_pow hN,mul_assoc]

/-- The manuscript's root-count step: a genuinely missing cyclic
interval of length D yields at least D+1 nonzero field points
where the cyclic expression is nonzero. -/
theorem cyclic_missing_lower [Fintype E] [DecidableEq E]
    [NeZero (Fintype.card E-1)] {D : ℕ} (a : ZMod (Fintype.card E-1)→E)
    (s : ZMod (Fintype.card E-1)) (d : D<Fintype.card E-1)
    (absent : ∀ i : ZMod (Fintype.card E-1), Fintype.card E-1-D ≤ i.val → a (i-s)=0)
    (nonzero : ∃ x : E,x≠0 ∧ (∑ i,a i*x^i.val)≠0) :
    D+1≤((univ.erase (0:E)).filter fun x => (∑ i,a i*x^i.val)≠0).card := by
  classical
  let N := Fintype.card E-1
  let f : E→E := fun x => ∑ i,a i*x^i.val
  let P : E[X] := ∑ i : ZMod N, C (a (i-s))*X^i.val
  have eval (x : E) (hx : x≠0) : P.eval x=f x*x^s.val := by
    unfold P
    simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
    exact shift_sum a s x (FiniteField.pow_card_sub_one_eq_one x hx)
  have nz : P≠0 := by
    obtain ⟨x,hx,e⟩ := nonzero
    intro z
    exact (mul_ne_zero e (pow_ne_zero _ hx)) ((eval x hx).symm.trans (by simp [z]))
  have deg : P.natDegree≤N-D-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    unfold P
    rw [finset_sum_coeff]
    apply sum_eq_zero
    intro i _
    by_cases con : i.val=k
    · rw [absent i (by dsimp [N] at hk; omega),map_zero,zero_mul,coeff_zero]
    · simp [coeff_C_mul,coeff_X_pow,Ne.symm con]
  let U := univ.erase (0:E)
  let R := U.filter fun x => f x=0
  let S := U.filter fun x => f x≠0
  have roots : R.val⊆P.roots := by
    intro x hx
    obtain ⟨⟨xn,_⟩,eq⟩ := mem_filter.mp (Finset.mem_def.mpr hx) |>.imp_left mem_erase.mp
    exact mem_roots'.mpr ⟨nz,by
      change P.eval x=0
      rw [eval x xn,eq,zero_mul]⟩
  have rc := card_le_degree_of_subset_roots roots
  have eq : R.card+S.card=N := by
    have pc := card_filter_add_card_filter_not (s:=U) (fun x => f x=0)
    rw [show U.card=N by simp [U,N]] at pc
    exact pc
  change D+1≤S.card
  dsimp [N] at *
  omega


section TraceIndicator

variable {K : Type*} [Field K] [Fintype K] [Algebra K E]

def indicator (L : E→ₗ[K] E) (b : K) (x : E) : K :=
  1-(Algebra.trace K E (L x/x)-b)^(Fintype.card K-1)

theorem indicator_nonzero (L : E→ₗ[K] E) (b : K) (x : E) :
    indicator L b x≠0 ↔ Algebra.trace K E (L x/x)=b := by
  classical
  have qp : Fintype.card K-1≠0 := by
    have p := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)
    omega
  by_cases h : Algebra.trace K E (L x/x)=b
  · simp [indicator,h,zero_pow qp]
  · have z := FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h)
    simp [indicator,z,h]

/-- For the actual trace fiber, the missing-coefficient argument
requires a represented indicator and one nonzero point in the fiber.
No further size or prime-field condition is needed for this step. -/
theorem trace_missing_lower [DecidableEq K] [Fintype E] [DecidableEq E] [NeZero (Fintype.card E-1)]
    (L : E→ₗ[K] E) (b : K) {D : ℕ} (a : ZMod (Fintype.card E-1)→E)
    (s : ZMod (Fintype.card E-1)) (d : D<Fintype.card E-1)
    (absent : ∀ i : ZMod (Fintype.card E-1), Fintype.card E-1-D ≤ i.val → a (i-s)=0)
    (representation : ∀ x : E,x≠0 → (∑ i,a i*x^i.val)=algebraMap K E (indicator L b x))
    (nonempty : ∃ x : E,x≠0 ∧ Algebra.trace K E (L x/x)=b) :
    D+1≤((univ.erase (0:E)).filter fun x => Algebra.trace K E (L x/x)=b).card := by
  have core (x : E) (hn : x≠0) : (∑ i,a i*x^i.val)≠0 ↔ Algebra.trace K E (L x/x)=b := by
    rw [representation x hn,map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective,indicator_nonzero]
  obtain ⟨x,xn,e⟩ := nonempty
  have h := cyclic_missing_lower a s d absent ⟨x,xn,(core x xn).mpr e⟩
  have eq : ((univ.erase (0:E)).filter fun x => (∑ i,a i*x^i.val)≠0) =
      (univ.erase (0:E)).filter (fun x => Algebra.trace K E (L x/x)=b) := by
    ext y
    simp only [mem_filter,mem_erase,mem_univ,and_true]
    exact and_congr_right (core y)
  rwa [eq] at h

end TraceIndicator

end TraceSwitching.RootGap
