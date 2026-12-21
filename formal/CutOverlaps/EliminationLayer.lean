import CutOverlaps.EliminationDifference

/-! Collect coefficients by the power of the second
coordinate. No loss of degree occurs in this conversion. -/

noncomputable section
open MvPolynomial
namespace CutOverlaps.Elimination

variable {p : Poly} {n d : ℕ}

def layer (p : Poly) (i : ℕ) : Polynomial ℂ :=
  ∑ a ∈ p.support.filter (fun a => a 1 = i),
    Polynomial.C (coeff a p) * Polynomial.X^(a 0)

theorem layer_degree (small : p ∈ box d d 0) (i : ℕ) : (layer p i).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  have bound := ((mem_restrictSupport_iff ℂ (s := exponents d d 0)).mp small) (Finset.mem_filter.mp ha).1
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_X_pow]
  exact bound.1

theorem evaluate (small : p ∈ box d d 0) (big : d < n) (u : Fin 3 → ℂ) :
    eval u p = ∑ i ∈ Finset.range n, (layer p i).eval (u 0) * u 1 ^ i := by
  have index (a) (ha : a ∈ p.support) : a 1 ∈ Finset.range n :=
    Finset.mem_range.mpr ((((mem_restrictSupport_iff ℂ (s := exponents d d 0)).mp small) ha).2.1.trans_lt big)
  conv_lhs => rw [p.as_sum,map_sum,←Finset.sum_fiberwise_of_maps_to index]
  apply Finset.sum_congr rfl
  intro i _
  rw [layer,Polynomial.eval_finset_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp ha
  have zero := Nat.eq_zero_of_le_zero (((mem_restrictSupport_iff ℂ (s := exponents d d 0)).mp small) mem).2.2
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,eq,zero,
    pow_zero,mul_one,mul_assoc]

theorem Graph.equation {f : ℂ → ℂ} {U : Set ℂ} (h : Graph d f U) (big : d < n) :
    Barrier.Equation n f U := by
  obtain ⟨p,ne,small,eq⟩ := h
  refine ⟨layer p,fun i _ => (layer_degree small i).trans big.le,?_,?_⟩
  · by_contra! all
    apply ne
    apply MvPolynomial.funext
    intro u
    rw [evaluate small big,map_zero]
    exact Finset.sum_eq_zero fun i hi => by rw [all i hi,Polynomial.eval_zero,zero_mul]
  intro z hz
  exact (evaluate small big ![z,f z,0]).symm.trans (eq z hz)

end CutOverlaps.Elimination
