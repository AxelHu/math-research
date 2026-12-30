module
public import RankTransport.Comparison
public import Mathlib.Algebra.Field.ZMod

/-!
# One binary functional on each row in characteristic two
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

variable {K I : Type*} [Field K] [Fintype K] [CharP K 2]
  [Fintype I] [DecidableEq I]

def binaryMap (p : K →+ K) := ∀ x, p x = 0 ∨ p x = 1

lemma split_binary_row (A : Matrix I I K) (hd : A.det ≠ 0) (i : I) :
    ∃ p : K →+ K, binaryMap p ∧ (A.updateRow i (fun j => p (A i j))).det ≠ 0 := by
  let : Algebra (ZMod 2) K := (ZMod.castHom (by rfl : 2 ∣ 2) K).toAlgebra
  let B := Module.finBasis (ZMod 2) K
  let J := Fin (finrank (ZMod 2) K)
  let π (a : J) : K →+ K :=
    (algebraMap (ZMod 2) K).toAddMonoidHom.comp (B.coord a).toAddMonoidHom
  have hp (a : J) : binaryMap (π a) := by
    intro x
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    change algebraMap (ZMod 2) K (B.coord a x) = 0 ∨
      algebraMap (ZMod 2) K (B.coord a x) = 1
    rcases hz (B.coord a x) with h|h <;> simp [h]
  let row (a : J) := fun j => π a (A i j)
  have hr : (∑ a : J, B a • row a) = A i := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Eq.trans ?_ (B.sum_repr (A i j))
    refine sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def,mul_comm]
    rfl
  by_contra! hn
  have he : (A.updateRow i (∑ a : J, B a • row a)).det =
      ∑ a : J, (A.updateRow i (B a • row a)).det :=
    Matrix.detRowAlternating.map_update_sum univ i (fun a : J => B a • row a) (fun j => A j)
  rw [hr,Matrix.updateRow_eq_self] at he
  apply hd
  rw [he]
  refine sum_eq_zero fun a _ => ?_
  rw [Matrix.det_updateRow_smul,show (A.updateRow i (row a)).det = 0 from hn (π a) (hp a),mul_zero]

lemma extract_part (A : Matrix I I K) (hd : A.det ≠ 0) (S : Finset I) :
    ∃ p : I → K →+ K, (∀ i ∈ S, binaryMap (p i)) ∧
      (∀ i ∉ S, p i = AddMonoidHom.id K) ∧
      (Matrix.of fun i j => p i (A i j)).det ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => AddMonoidHom.id K,by simp,fun _ _ => rfl,hd⟩
  | @insert i S hi ih =>
    obtain ⟨p,hp,hu,he⟩ := ih
    let D := Matrix.of fun i j => p i (A i j)
    obtain ⟨f,hf,hg⟩ := split_binary_row D he i
    refine ⟨Function.update p i f,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with hj|hj
      · subst j; simpa using hf
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      exact hp j hj
    · intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hj (mem_insert.mpr (Or.inl h)))]
      exact hu j (fun h => hj (mem_insert_of_mem h))
    have hm : (Matrix.of fun j k => Function.update p i f j (A j k)) =
        D.updateRow i (fun j => f (D i j)) := by
      ext j k
      by_cases hj : j = i
      · subst j; simp [D,hu i hi]
      simp [D,hj]
    rw [hm]
    exact hg

theorem extract_binary (A : Matrix I I K) (hl : LinearIndependent K A.col) :
    ∃ p : I → K →+ K, (∀ i, binaryMap (p i)) ∧
      Function.Injective (Matrix.of fun i j => p i (A i j)).mulVec := by
  have hd := (A.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_col_iff_isUnit.mp hl)).ne_zero
  obtain ⟨p,hp,_,he⟩ := extract_part A hd univ
  exact ⟨p,fun i => hp i (mem_univ _),Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))⟩

end
end PhasePrices.RankTransport
