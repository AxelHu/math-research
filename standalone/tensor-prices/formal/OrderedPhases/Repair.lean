module

public import OrderedPhases.Circle
public import Mathlib.Algebra.Module.Projective

@[expose] public section

/-!
# A finite family giving exact coordinatewise repair

Split the integer incidence map over its image and apply the complementary
projection to each standard basis vector. Lift these projected vectors.
One word per input then gives a local comparison phase, with the error at
each input exactly the corresponding word defect. There is no need to
choose a basis of the relation lattice or estimate a right inverse.
-/

namespace OrderedPhases

variable {X J D : Type*} (L : J → X → D)

def Repairs [Fintype J] (W : X → Word X) : Prop :=
  (∀ x, Cancels L (W x)) ∧
  ∀ q : X → Circle, Factors L (fun x => q x * (readWord q (W x))⁻¹)

variable [DecidableEq X] [DecidableEq D] [Fintype J] [Fintype X] [Fintype D]

omit [DecidableEq X] [Fintype J] [Fintype D] in
theorem splitting : ∃ S : (X → ℤ) →ₗ[ℤ] (X → ℤ),
    (∀ z, z - S z ∈ relations L) ∧ relations L ≤ S.ker := by
  let M := eval (incidence L)
  obtain ⟨f,hf⟩ := Module.projective_lifting_property M.rangeRestrict
    (LinearMap.id : M.range →ₗ[ℤ] M.range)
    (LinearMap.range_eq_top.mp M.range_rangeRestrict)
  refine ⟨f.comp M.rangeRestrict,fun z => ?_,fun z hz => ?_⟩
  · change M (z - f (M.rangeRestrict z)) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrArg Subtype.val (DFunLike.congr_fun hf (M.rangeRestrict z))).symm
  have he : M.rangeRestrict z = 0 := Subtype.ext hz
  rw [LinearMap.mem_ker,LinearMap.comp_apply,he,map_zero]

theorem repair_words (h : Lifts L) : ∃ W : X → Word X, Repairs L W := by
  obtain ⟨S,hs,hk⟩ := splitting L
  choose W hc hw using fun x => h _ (hs (Pi.single x 1))
  refine ⟨W,hc,fun q => ?_⟩
  let t := angle ∘ q
  let v := (eval t).comp S
  have hv : Local L (fun x => v (Pi.single x 1)) := by
    rw [local_iff,eval_generators]
    intro z hz
    change eval t (S z) = 0
    rw [show S z = 0 from hk hz,map_zero]
  have he (x : X) : (v (Pi.single x 1)).toCircle = q x * (readWord q (W x))⁻¹ := by
    have hw' := eval_count t (W x)
    rw [hw,map_sub,eval_single] at hw'
    have he' : v (Pi.single x 1) = t x - signed t (W x) := by
      rw [← hw',sub_sub_cancel]
      rfl
    rw [he',sub_eq_add_neg,AddCircle.toCircle_add,AddCircle.toCircle_neg,exp_word]
    simp only [t,Function.comp_apply,exp_angle]
  obtain ⟨u,hu⟩ := hv
  refine ⟨fun j s => (u j s).toCircle,fun x => ?_⟩
  simpa only [he x,exp_sum] using congrArg AddCircle.toCircle (hu x)

end OrderedPhases
