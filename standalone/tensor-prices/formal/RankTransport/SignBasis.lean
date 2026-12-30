module
public import RankTransport.Deletion

/-!
# Antipodal bases of the sign cube in odd characteristic
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K]

def signVector (K : Type*) [Field K] (x : I → Bool) (j : I) : K :=
  if x j then 1 else -1

def signTable (K : Type*) [Field K] (a : I → I → Bool) : Matrix I I K :=
  Matrix.of fun j i => signVector K (a i) j

lemma sign_span (K I : Type*) [Field K] (h : (2 : K) ≠ 0) [Fintype I] :
    span K (Set.range (signVector (I := I) K)) = ⊤ := by
  classical
  let V := span K (Set.range (signVector (I := I) K))
  have hm (x : I → Bool) : signVector K x ∈ V := subset_span ⟨x,rfl⟩
  rw [eq_top_iff, ← (Pi.basisFun K I).span_eq, span_le]
  rintro _ ⟨i,rfl⟩
  let u (j : I) := if i = j then true else false
  have he : (Pi.basisFun K I) i =
      (2 : K)⁻¹ • (signVector K u - signVector K (zeroWord I)) := by
    rw [Pi.basisFun_apply]
    funext j
    by_cases hj : j = i
    · subst j
      simp [signVector,zeroWord,u,one_add_one_eq_two,inv_mul_cancel₀ h]
    simp [signVector,zeroWord,u,hj,Ne.symm hj]
  rw [he]
  exact V.smul_mem _ (V.sub_mem (hm _) (hm _))

lemma sign_basis (K I : Type*) [Field K] (h : (2 : K) ≠ 0) [Fintype I] [DecidableEq I] :
    ∃ a : I → I → Bool, IsUnit (signTable K a).det := by
  obtain ⟨J,f,hf,hs,hi⟩ := exists_linearIndependent' K (signVector (I := I) K)
  rw [sign_span K I h] at hs
  let B := Basis.mk hi hs.ge
  let : Fintype J := Fintype.ofInjective f hf
  have hj := finrank_eq_card_basis B
  rw [Module.finrank_pi] at hj
  let e : I ≃ J := Fintype.equivOfCardEq hj
  let a := f ∘ e
  have ha : LinearIndependent K (signTable K a).col := hi.comp e e.injective
  exact ⟨a, (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp ha)⟩

def antipode (x : I → Bool) (b : Bool) := fun j => if b then x j else !x j

def orbitWords (a : I → I → Bool) (z : I × Bool) := antipode (a z.1) z.2

omit [Fintype I] [DecidableEq I] in
lemma sign_antipode (x : I → Bool) (b : Bool) (j : I) :
    signVector K (antipode x b) j = (if b then 1 else -1) * signVector K x j := by
  cases hx : x j <;> cases b <;> simp [antipode,signVector,hx]

lemma inverse_reads (a : I → I → Bool) (ha : IsUnit (signTable K a).det)
    (i j : I) (b : Bool) :
    (∑ k, (signTable K a)⁻¹ i k * signVector K (antipode (a j) b) k) =
      (if b then 1 else -1) * (if i = j then 1 else 0) := by
  have h := congrArg (fun A : Matrix I I K => A i j)
    ((signTable K a).nonsing_inv_mul ha)
  simp only [Matrix.mul_apply,Matrix.one_apply] at h
  rw [← h,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sign_antipode]
  change _ * (_ * signTable K a k j) = _
  ring

lemma orbit_injective (a : I → I → Bool) (ha : IsUnit (signTable K a).det) :
    Function.Injective (orbitWords a) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  change antipode (a i) b = antipode (a j) c at he
  have hij : i = j := by
    by_contra h
    have hu := inverse_reads a ha i i b
    rw [he,inverse_reads a ha i j c] at hu
    cases b <;> simp [h] at hu
  subst j
  have h := congrFun he i
  have hbc : b = c := by
    cases b <;> cases c <;> simp_all [antipode]
  rw [hbc]

end
end PhasePrices.RankTransport
