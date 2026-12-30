module
public import RankTransport.SignBasis
public import RankTransport.Cube

/-!
# The distribution uniform on antipodal basis pairs
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

def halfMass (I : Type*) (_ : I) : ℝ := 1/2

def pairMass (I : Type*) [Fintype I] : ℝ := 1 / (2 * Fintype.card I)

def orbitLaw (a : I → I → Bool) (x : I → Bool) :=
  if x ∈ univ.image (orbitWords a) then pairMass I else 0

omit [DecidableEq I] in
lemma binary_half (x : I → Bool) :
    binary (halfMass I) x = (1 / 2 : ℝ)^Fintype.card I := by
  have h (b : Bool) : letter (1/2) b = 1/2 := by cases b <;> norm_num [letter]
  simp only [binary,halfMass,h,prod_const,card_univ]

omit [DecidableEq I] in
lemma pairMass_nn (I : Type*) [Fintype I] : 0 ≤ pairMass I := by
  unfold pairMass
  positivity

omit [DecidableEq I] in
lemma orbit_nonneg (a : I → I → Bool) (x) : 0 ≤ orbitLaw a x := by
  unfold orbitLaw
  split
  · exact pairMass_nn _
  exact le_rfl

lemma orbit_expectation (a : I → I → Bool) (hin : Function.Injective (orbitWords a))
    (F : (I → Bool) → ℝ) :
    (∑ x, orbitLaw a x * F x) =
      pairMass I * ∑ i, (F (antipode (a i) true) + F (antipode (a i) false)) := by
  simp only [orbitLaw,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_image hin.injOn,← mul_sum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,orbitWords]

lemma orbit_normalized (a : I → I → Bool) (hin : Function.Injective (orbitWords a))
    (hp : 0 < Fintype.card I) : ∑ x, orbitLaw a x = 1 := by
  have h := orbit_expectation a hin (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at h
  rw [h,pairMass]
  have hf : (0 : ℝ) < Fintype.card I := by exact_mod_cast hp
  field_simp
  norm_num

omit [DecidableEq I] in
lemma orbit_cap (a : I → I → Bool) (hp : 0 < Fintype.card I) :
    capBudget (orbitLaw a) (binary (halfMass I)) (oddMax (Fintype.card I)) := by
  have hf : (0 : ℝ) < Fintype.card I := by exact_mod_cast hp
  unfold oddMax
  refine ⟨by positivity,fun x => ?_⟩
  rw [binary_half,orbitLaw,pairMass]
  split
  · exact le_of_eq (by field_simp)
  rw [mul_zero]
  positivity

variable {K : Type*} [Field K]

omit [DecidableEq I] in
lemma signed_read (x : I → Bool) (r : I → K) :
    (∑ k, r k * signVector K x k) = 2 * readWord x r - (∑ k, r k) := by
  rw [readWord,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : x i <;> simp [signVector,h]
  ring

omit [DecidableEq I] in
lemma antipodal_read (x : I → Bool) (r : I → K) :
    readWord (antipode x true) r + readWord (antipode x false) r = ∑ k, r k := by
  rw [readWord,readWord, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : x i <;> simp [antipode,h]

def missedAt (r : I → K) (z : K) (x : I → Bool) : ℝ := if readWord x r = z then 0 else 1

def doubleMiss (a : I → I → Bool) (r : I → K) (z : K) (i : I) :=
  missedAt r z (antipode (a i) true) + missedAt r z (antipode (a i) false)

lemma loss_orbit (a : I → I → Bool) (hin : Function.Injective (orbitWords a))
    (r : I → K) (z : K) :
    rowLoss (orbitLaw a) r z = pairMass I * ∑ i, doubleMiss a r z i := by
  unfold rowLoss doubleMiss
  rw [← orbit_expectation _ hin (missedAt r z)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : readWord x r = z <;> simp [missedAt,h]

omit [DecidableEq I] in
lemma doubleMiss_nn (a : I → I → Bool) (r : I → K) (z : K) (i) : 0 ≤ doubleMiss a r z i := by
  unfold doubleMiss missedAt
  split <;> split <;> norm_num

omit [DecidableEq I] in
lemma unit_error : pairMass I * 2 = 1 / (Fintype.card I : ℝ) := by
  rw [pairMass,mul_comm, ← mul_div_assoc]
  ring_nf

end
end PhasePrices.RankTransport
