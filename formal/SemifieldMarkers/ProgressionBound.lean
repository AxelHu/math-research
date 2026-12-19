import SemifieldMarkers.ProgressionMask
import SemifieldMarkers.Core
import Mathlib.Algebra.MvPolynomial.Monad

/-! The local bound for the actual centre-dependent progression tests,
before the final affine-subspace averaging step. -/

namespace SemifieldMarkers.Progressions

open Finset MvPolynomial
open scoped BigOperators

variable {p u : ℕ} [Fact p.Prime]

noncomputable def translatePoly (x : Vec p u) (P : MvPolynomial (Fin u) (ZMod p)) :
    MvPolynomial (Fin u) (ZMod p) :=
  bind₁ (fun i => X i-C (x i)) P

theorem translate_eval (x y : Vec p u) (P : MvPolynomial (Fin u) (ZMod p)) :
    eval y (translatePoly x P) = eval (y-x) P := by
  unfold translatePoly eval
  rw [eval₂Hom_bind₁]
  simp only [map_sub,eval₂Hom_X',eval₂Hom_C,RingHom.id_apply]
  rfl

theorem translate_degree (x : Vec p u) (P : MvPolynomial (Fin u) (ZMod p)) :
    (translatePoly x P).totalDegree ≤ P.totalDegree := by
  classical
  let T : Fin u → MvPolynomial (Fin u) (ZMod p) := fun i => X i-C (x i)
  have hT (i : Fin u) : (T i).totalDegree ≤ 1 := by
    exact (totalDegree_sub _ _).trans (by simp)
  change (bind₁ T P).totalDegree ≤ _
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  have hd : (∑ i ∈ e.support, (T i ^ e i).totalDegree) ≤ ∑ i ∈ e.support, e i :=
    sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) (hT i))
  exact hd.trans (le_totalDegree he)

noncomputable def maskPoly {ι : Type*} [Fintype ι] (x : Vec p u)
    (R : ι → MvPolynomial (Fin u) (ZMod p)) : MvPolynomial (Fin u) (ZMod p) :=
  ∏ i, (1-(translatePoly x (R i))^(p-1))

theorem mask_eval {ι : Type*} [Fintype ι] (x y : Vec p u)
    (R : ι → MvPolynomial (Fin u) (ZMod p)) :
    eval y (maskPoly x R) = testMask (fun i b => eval b (R i)) (y-x) := by
  simp only [maskPoly,testMask,delta,map_prod,map_sub,map_one,map_pow,translate_eval]

theorem mask_degree {ι : Type*} [Fintype ι] (x : Vec p u)
    (R : ι → MvPolynomial (Fin u) (ZMod p)) :
    (maskPoly x R).totalDegree ≤ (p-1) * ∑ i, (R i).totalDegree := by
  unfold maskPoly
  apply (totalDegree_finset_prod _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hh := (totalDegree_pow (translatePoly x (R i)) (p-1)).trans
    (Nat.mul_le_mul_left _ (translate_degree x (R i)))
  exact (totalDegree_sub _ _).trans (max_le (by simp) hh)

/-- The quantitative cap on a set without any nonzero marked progression,
with the explicit degree budget and explicit monomial counts of §4. -/
theorem no_progressions_card {ι : Type*} [Fintype ι] (D : ℕ)
    (S : Set (Vec p u)) [Fintype S]
    (R : S → ι → MvPolynomial (Fin u) (ZMod p))
    (hzero : ∀ x i, eval 0 (R x i) = 0)
    (hdeg : ∀ x, (∑ i, (R x i).totalDegree) ≤ D)
    (hn : ∀ (x : S) (b : Vec p u), b ≠ 0 →
      (x:Vec p u)+b ∈ S → (x:Vec p u)-b ∈ S → (∀ i, eval b (R x i) = 0) → False) :
    Fintype.card S ≤ 3 * Fintype.card (Code p u) * Fintype.card (BoundedCode p u ((p-1)*D)) := by
  classical
  obtain ⟨C,hC⟩ := center_separation ((p-1)*D)
    (fun x : S => maskPoly (x:Vec p u) (R x))
    (fun x => (mask_degree _ _).trans (Nat.mul_le_mul_left _ (hdeg x)))
  have hh := SemifieldMarkers.masked_diagonal
    (fun (c : Code p u) (x : S) => feature c (x:Vec p u))
    (fun c y z => xSlice c (y:Vec p u) (z:Vec p u))
    (fun (c : Code p u) (y : S) => feature c (y:Vec p u))
    (fun c z x => ySlice c (x:Vec p u) (z:Vec p u))
    (fun (c : Code p u) (z : S) => feature c (z:Vec p u))
    (fun c x y => zSlice c (x:Vec p u) (y:Vec p u))
    (fun a x => C x a) (fun c (y : S) => monomialFeature c (y:Vec p u))
    (by
      intro x y z
      rw [← diagonal_of_no_progression S (fun x i b => eval b (R x i)) hzero hn x y z,
        arithmetic_slices,← mask_eval,hC]
    )
  calc
    _ ≤ (Fintype.card (Code p u) + Fintype.card (Code p u) + Fintype.card (Code p u)) *
        Fintype.card (BoundedCode p u ((p-1)*D)) := hh
    _ = _ := by ring

def survives {ι : Type*} (S : Set (Vec p u)) (R : S → ι → MvPolynomial (Fin u) (ZMod p))
    (x : S) (b : Vec p u) : Prop :=
  b ≠ 0 ∧ (x:Vec p u)+b ∈ S ∧ (x:Vec p u)-b ∈ S ∧ ∀ i, eval b (R x i)=0

def Good {ι : Type*} (S : Set (Vec p u)) (R : S → ι → MvPolynomial (Fin u) (ZMod p))
    (x : S) : Prop :=
  ∃ b, survives S R x b

def Survivors {ι : Type*} (S : Set (Vec p u))
    (R : S → ι → MvPolynomial (Fin u) (ZMod p)) :=
  {xb : S × Vec p u // survives S R xb.1 xb.2}

/-- Without the no-progression hypothesis, the same bound subtracts
from the number of possible centres: each remaining centre supplies
at least one distinct ordered pair. This is the local (a=u) count. -/
theorem progression_count_local {ι : Type*} [Fintype ι] (D : ℕ)
    (S : Set (Vec p u)) [Fintype S]
    (R : S → ι → MvPolynomial (Fin u) (ZMod p))
    (hzero : ∀ x i, eval 0 (R x i) = 0)
    (hdeg : ∀ x, (∑ i, (R x i).totalDegree) ≤ D) :
    Fintype.card S - 3 * Fintype.card (Code p u) * Fintype.card (BoundedCode p u ((p-1)*D)) ≤
      Nat.card (Survivors S R) := by
  classical
  let T : Set (Vec p u) := {a | ∃ ha : a∈S, ¬Good S R ⟨a,ha⟩}
  let fromT : T → S := fun x => ⟨x.val,x.property.choose⟩
  letI : Fintype T := Fintype.ofFinite T
  have ht := no_progressions_card D T (fun x => R (fromT x))
    (fun x i => hzero (fromT x) i) (fun x => hdeg (fromT x)) (by
      intro x b hb hx hy hR
      have hbad : ¬Good S R (fromT x) := x.property.choose_spec
      exact hbad ⟨b,hb,hx.choose,hy.choose,hR⟩)
  let e : T ≃ {x : S // ¬Good S R x} :=
    { toFun := fun x => ⟨fromT x,x.property.choose_spec⟩
      invFun := fun x => ⟨x.val.val,⟨x.val.property,x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT := Fintype.card_congr e
  have hc := Fintype.card_subtype_compl (Good S R)
  let send : {x : S // Good S R x} → Survivors S R := fun x =>
    ⟨(x.val,x.property.choose),x.property.choose_spec⟩
  have hsend : Function.Injective send := by
    intro x y he
    exact Subtype.ext (congrArg (fun a : Survivors S R => a.val.1) he)
  letI : Fintype (Survivors S R) := by unfold Survivors; infer_instance
  have hG := Fintype.card_le_of_injective send hsend
  rw [Fintype.card_eq_nat_card (α := Survivors S R)] at hG
  rw [hT,hc] at ht
  omega

end SemifieldMarkers.Progressions
