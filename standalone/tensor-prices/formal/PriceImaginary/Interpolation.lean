module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# No observation below the interpolation threshold

Any single row P of the first list gives a polynomial product of all
differences P-Q over the second list. This polynomial vanishes everywhere
on the evaluation set. One factor must vanish identically. Cancelling the
common row preserves the hypotheses, including all multiplicities.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {x : ι → K} {e : ℕ}

private theorem row_mem (hx : Function.Injective x)
    (p : K[X]) (s : Multiset K[X]) (hp : p.natDegree ≤ e)
    (hs : ∀ q ∈ s, q.natDegree ≤ e) (hn : s.card * e < Fintype.card ι)
    (hm : ∀ i, p.eval (x i) ∈ s.map (eval (x i))) : p ∈ s := by
  let t := s.map (fun q => p - q)
  have hd : t.prod.natDegree ≤ s.card * e := by
    apply (natDegree_multiset_prod_le t).trans
    have he : (t.map natDegree).card • e = s.card * e := by simp [t]
    rw [← he]
    apply Multiset.sum_le_card_nsmul
    intro d h
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp h
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
    exact (natDegree_sub_le p q).trans (max_le hp (hs q hq))
  have hz : t.prod = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx _ (hd.trans_lt hn)
    intro i
    obtain ⟨q, hq, hqp⟩ := Multiset.mem_map.mp (hm i)
    rw [eval_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨p - q, Multiset.mem_map_of_mem _ hq,
      by rw [eval_sub, hqp, sub_self]⟩
  obtain ⟨q, hq, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  exact (sub_eq_zero.mp he).symm ▸ hq

/-- The two multisets of polynomials coincide, over any field,
if the number of distinct evaluation points exceeds length times degree. -/
theorem matched_exact (hx : Function.Injective x) (s t : Multiset K[X])
    (hs : ∀ p ∈ s, p.natDegree ≤ e) (ht : ∀ q ∈ t, q.natDegree ≤ e)
    (hc : s.card = t.card) (hn : t.card * e < Fintype.card ι)
    (hm : ∀ i, s.map (eval (x i)) = t.map (eval (x i))) : s = t := by
  induction s using Multiset.induction_on generalizing t with
  | empty => exact (Multiset.card_eq_zero.mp hc.symm).symm
  | cons p s ih =>
    have hp := row_mem hx p t (hs _ (Multiset.mem_cons_self ..)) ht hn
      (fun i => by rw [← hm i, Multiset.map_cons]; exact Multiset.mem_cons_self ..)
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hp
    rw [Multiset.card_cons, Multiset.card_cons, Nat.add_right_cancel_iff] at hc
    rw [Multiset.card_cons] at hn
    have he : s = u := ih u
      (fun q hq => hs q (Multiset.mem_cons.mpr (.inr hq)))
      (fun q hq => ht q (Multiset.mem_cons.mpr (.inr hq)))
      hc ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hn)
      (fun i => by simpa only [Multiset.map_cons, Multiset.cons_inj_right] using hm i)
    rw [he]

/-- A matched summand has phase ratio one for every weighting, even
if the matching permutations differ from one column to the next. -/
theorem matched_product {M : Type*} [CommMonoid M] (f : K[X] → M)
    (hx : Function.Injective x) (s t : Multiset K[X])
    (hs : ∀ p ∈ s, p.natDegree ≤ e) (ht : ∀ q ∈ t, q.natDegree ≤ e)
    (hc : s.card = t.card) (hn : t.card * e < Fintype.card ι)
    (hm : ∀ i, s.map (eval (x i)) = t.map (eval (x i))) :
    (s.map f).prod = (t.map f).prod := by
  rw [matched_exact hx s t hs ht hc hn hm]

/-- With p = e k - 1 evaluation sites, all orders below k pass the
strict interpolation inequality as soon as e is at least two. -/
theorem lower_affine {p k h : ℕ} (he : 2 ≤ e) (hp : p + 1 = e * k)
    (hh : h < k) : h * e < p := by
  have hw := Nat.mul_le_mul_left e hh
  rw [Nat.mul_succ, ← hp, mul_comm e h] at hw
  omega

end PhasePrices.Imaginary
