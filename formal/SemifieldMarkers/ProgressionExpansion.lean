import SemifieldMarkers.Progressions
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval

/-! Real monomials of the arithmetic-progression indicator, separated
according to whichever of the three blocks has few total exponents. -/

namespace SemifieldMarkers.Progressions

open Finset MvPolynomial
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

noncomputable def localPoly : MvPolynomial (Fin 3) (ZMod p) :=
  1 - (X 1+X 2-C 2*X 0)^(p-1)

noncomputable abbrev Mon :=
  ↥(localPoly p).support

private def triple (a b c : ZMod p) (i : Fin 3) : ZMod p :=
  if i.val=0 then a else if i.val=1 then b else c

private theorem totalDegree_local : (localPoly p).totalDegree ≤ p-1 := by
  unfold localPoly
  have hm : (C (2:ZMod p) * (X 0 : MvPolynomial (Fin 3) (ZMod p))).totalDegree ≤ 1 := by
    exact (totalDegree_mul _ _).trans (by simp)
  have hp : ((X 1 : MvPolynomial (Fin 3) (ZMod p))+X 2).totalDegree ≤ 1 := by
    exact (totalDegree_add _ _).trans (by simp)
  have hb := (totalDegree_sub (X 1+X 2) (C (2:ZMod p)*X 0)).trans (max_le hp hm)
  have hpow := (totalDegree_pow (X 1+X 2-C (2:ZMod p)*X 0) (p-1)).trans
    (Nat.mul_le_mul_left (p-1) hb)
  exact (totalDegree_sub _ _).trans (max_le (by simp) (by simpa using hpow))

private theorem local_eval (a b c : ZMod p) :
    delta (b+c-2*a) =
      ∑ e : Mon p, (localPoly p).coeff e.val *
         (a^(e.val 0)*b^(e.val 1)*c^(e.val 2)) := by
  classical
  have he : eval (triple p a b c) (localPoly p) = delta (b+c-2*a) := by
    simp [localPoly,delta,triple]
  rw [← he,eval_eq']
  have hs := Finset.sum_subtype (F := inferInstanceAs (Fintype (Mon p))) (s := (localPoly p).support)
    (fun _ => Iff.rfl)
    (fun e => (localPoly p).coeff e * ∏ j, triple p a b c j ^ e j)
  rw [hs]
  apply sum_congr rfl
  intro e _
  rw [Fin.prod_univ_three]
  rfl

theorem per_coordinate_degree (e : Mon p) : ∑ j : Fin 3, e.val j ≤ p-1 := by
  have h := (le_totalDegree e.property).trans (totalDegree_local p)
  simpa [Finsupp.sum_fintype] using h

theorem exponent_lt (e : Mon p) (j : Fin 3) : e.val j < p := by
  have h := (single_le_sum (f := fun i : Fin 3 => e.val i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (per_coordinate_degree p e)
  have hp := (Fact.out : p.Prime).pos
  omega

variable {p} {u : ℕ}

def blockMass (a : Fin u → Mon p) (i : Fin 3) : ℕ := ∑ j, (a j).val i

theorem block_bound (a : Fin u → Mon p) : (∑ i, blockMass a i) ≤ (p-1)*u := by
  unfold blockMass
  rw [sum_comm]
  calc
    _ ≤ ∑ _j : Fin u, (p-1) := sum_le_sum fun j _ => per_coordinate_degree p (a j)
    _ = _ := by simp [Nat.mul_comm]

theorem some_low_block (a : Fin u → Mon p) :
    ∃ i, blockMass a i ≤ (p-1)*u/3 := by
  by_contra! hh
  have h := block_bound a
  rw [Fin.sum_univ_three] at h
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  omega

def Code (p u : ℕ) :=
  {g : Fin u → Fin p // (∑ j, (g j).val) ≤ (p-1)*u/3}

instance : Fintype (Code p u) := by
  unfold Code
  infer_instance

def encode (a : Fin u → Mon p) (i : Fin 3) (h : blockMass a i ≤ (p-1)*u/3) : Code p u :=
  ⟨fun j => ⟨(a j).val i, exponent_lt p (a j) i⟩,h⟩

noncomputable def weight (a : Fin u → Mon p) : ZMod p :=
  ∏ j, (localPoly p).coeff (a j).val

def powers (a : Fin u → Mon p) (i : Fin 3) (x : Vec p u) : ZMod p :=
  ∏ j, x j ^ (a j).val i

theorem arithmetic_expansion (x y z : Vec p u) :
    arithmeticMask x y z =
      ∑ a : (Fin u → Mon p), weight a * (powers a 0 x * powers a 1 y * powers a 2 z) := by
  unfold arithmeticMask
  simp_rw [local_eval p]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  simp only [weight,powers,prod_mul_distrib]

noncomputable def chosen (a : Fin u → Mon p) : Fin 3 := (some_low_block a).choose

noncomputable def chosenCode (a : Fin u → Mon p) : Code p u :=
  encode a (chosen a) (some_low_block a).choose_spec

def feature (a : Code p u) (x : Vec p u) : ZMod p :=
  ∏ j, x j ^ (a.val j).val

theorem chosen_feature (a : Fin u → Mon p) (x : Vec p u) :
    feature (chosenCode a) x = powers a (chosen a) x := rfl

noncomputable def xSlice (c : Code p u) (y z : Vec p u) : ZMod p := by
  classical
  exact ∑ a : (Fin u → Mon p), if chosen a=0 ∧ chosenCode a=c then
    weight a*(powers a 1 y * powers a 2 z) else 0

noncomputable def ySlice (c : Code p u) (x z : Vec p u) : ZMod p := by
  classical
  exact ∑ a : (Fin u → Mon p), if chosen a=1 ∧ chosenCode a=c then
    weight a*(powers a 0 x * powers a 2 z) else 0

noncomputable def zSlice (c : Code p u) (x y : Vec p u) : ZMod p := by
  classical
  exact ∑ a : (Fin u → Mon p), if chosen a=2 ∧ chosenCode a=c then
    weight a*(powers a 0 x * powers a 1 y) else 0

/-- The actual arithmetic indicator is decomposed with at most three
times the number of low-degree monomials, without assuming its
slice decomposition as a hypothesis. -/
theorem arithmetic_slices (x y z : Vec p u) :
    arithmeticMask x y z =
      (∑ c, feature c x * xSlice c y z) +
      (∑ c, feature c y * ySlice c x z) +
      (∑ c, feature c z * zSlice c x y) := by
  classical
  rw [arithmetic_expansion]
  simp only [xSlice,ySlice,zSlice,mul_sum]
  rw [sum_comm (s := (univ : Finset (Code p u))) (t := univ),
    sum_comm (s := (univ : Finset (Code p u))) (t := univ),
    sum_comm (s := (univ : Finset (Code p u))) (t := univ),
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hcase : chosen a=0 ∨ chosen a=1 ∨ chosen a=2 :=
    (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 by decide) (chosen a)
  rcases hcase with h|h|h
  · simp [h,mul_ite,chosen_feature]
    ring
  · simp [h,mul_ite,chosen_feature]
    ring
  · simp [h,mul_ite,chosen_feature]
    ring

end SemifieldMarkers.Progressions
