module
public import CommutingLifts.PrimeEquation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div

/-!
# The top layer of the truncated polynomial ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Polynomial
namespace Cut

variable (K : Type*) [Field K] (e : ℕ)

def ideal : Ideal K[X] := Ideal.span {X^(e+1)}

abbrev Base := K[X] ⧸ ideal K e

abbrev quotient : K[X] →+* Base K e := Ideal.Quotient.mk (ideal K e)

def center : Base K e →+* K :=
  Ideal.Quotient.lift (ideal K e) (evalRingHom 0) (by
    intro q h
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h
    change eval 0 ((X : K[X])^(e+1)*r) = 0
    rw [eval_mul,eval_pow,eval_X,zero_pow (by omega : e+1 ≠ 0),zero_mul])

lemma centered (p : K[X]) : center K e (quotient K e p) = eval 0 p :=
  Ideal.Quotient.lift_mk _ _ _

def last : Base K e := quotient K e (X^e)

lemma annihilator (x : Base K e) :
    last K e * x = 0 ↔ center K e x = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change quotient K e (X^e) * quotient K e p = 0 ↔ center K e (quotient K e p) = 0
  rw [centered,← map_mul,Ideal.Quotient.eq_zero_iff_mem,ideal,Ideal.mem_span_singleton,
    pow_succ,mul_dvd_mul_iff_left (pow_ne_zero e X_ne_zero),X_dvd_iff,coeff_zero_eq_eval_zero]

lemma square (he : 0 < e) : last K e ^ 2 = 0 := by
  rw [sq,annihilator,last,centered,eval_pow,eval_X,zero_pow he.ne']

variable [CharP K 2]

instance characteristic : CharP (Base K e) 2 := by
  constructor
  intro n
  constructor
  · intro h
    exact (CharP.cast_eq_zero_iff K 2 n).mp
      (by rw [← map_natCast (center K e),h,map_zero])
  · intro h
    have hn := (CharP.cast_eq_zero_iff K 2 n).mpr h
    rw [← map_natCast ((quotient K e).comp C),hn,map_zero]

abbrev W := WittVector 2 K

def modPoly : (W K)[X] →+* K[X] := mapRingHom WittVector.constantCoeff
def reduce : (W K)[X] →+* Base K e := (quotient K e).comp (modPoly K)
def special : (W K)[X] →+* K := (evalRingHom 0).comp (modPoly K)

omit [CharP K 2] in
lemma center_reduce (a : (W K)[X]) :
    center K e (reduce K e a) = special K a := centered K e _

def coeff : W K →+* WTwo 2 (Base K e) :=
  (WittVector.truncate 2).comp (WittVector.map ((quotient K e).comp C))

def variableLift : WTwo 2 (Base K e) :=
  TruncatedWittVector.mk 2 (fun i => if i = 0 then quotient K e X else 0)

def evaluate : (W K)[X] →+* WTwo 2 (Base K e) :=
  eval₂RingHom (coeff K e) (variableLift K e)

omit [CharP K 2] in
lemma lift_reduce : reduce K e = (residue 2 (Base K e)).comp (evaluate K e) := by
  apply Polynomial.ringHom_ext
  · intro a
    change quotient K e ((C a).map WittVector.constantCoeff) =
      residue 2 (Base K e) (eval₂ (coeff K e) (variableLift K e) (C a))
    rw [map_C,eval₂_C]
    exact (WittVector.map_coeff ((quotient K e).comp C) a 0).symm
  · change quotient K e (X.map (WittVector.constantCoeff (p := 2) (R := K))) =
      residue 2 (Base K e) (eval₂ (coeff K e) (variableLift K e) X)
    rw [map_X,eval₂_X]
    rfl

open WittCoordinates in
theorem nil_square {f : (W K)[X]} (he : 0 < e)
    (hf : modPoly K f = X^e) : evaluate K e f ^ 2 = 0 := by
  have hz : residue 2 (Base K e) (evaluate K e f) ^ 2 = 0 := by
    change ((residue 2 (Base K e)).comp (evaluate K e) f) ^ 2 = 0
    rw [← lift_reduce,reduce,RingHom.comp_apply,hf]
    exact square K e he
  apply TruncatedWittVector.ext
  rw [Fin.forall_fin_two]
  constructor
  · change residue 2 (Base K e) (evaluate K e f ^ 2) = residue 2 (Base K e) 0
    rw [map_pow,hz,map_zero]
  · change second (evaluate K e f ^ 2) = second (0 : WTwo 2 (Base K e))
    rw [sq,second_mul,hz,zero_mul,mul_zero,add_zero,second_zero]

end Cut

end Jets

end
end CommutingLifts
