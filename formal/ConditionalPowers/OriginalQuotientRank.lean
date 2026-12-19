import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalQuotientRank
variable {S Z Y V:Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ V] in
theorem rank_mod (B:S→ₗ[ℝ]Y) (Q:Y→ₗ[ℝ]V) (sub:Q.ker≤B.range):
    Module.finrank ℝ (Q.comp B).range + Module.finrank ℝ Q.ker = Module.finrank ℝ B.range:=by
  let f:=Q.domRestrict B.range
  have rng:f.range=(Q.comp B).range:=by
    ext y
    constructor
    · rintro ⟨⟨_,x,hx⟩,rfl⟩; exact ⟨x,congrArg Q hx⟩
    · rintro ⟨x,rfl⟩;exact ⟨⟨B x,⟨x,rfl⟩⟩,rfl⟩
  let e:f.ker≃ₗ[ℝ]Q.ker:=
    { toFun:=fun z=>⟨z.val.val,z.property⟩
      invFun:=fun z=>⟨⟨z.val,sub z.property⟩,z.property⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
  rw [←rng,←e.finrank_eq]
  exact f.finrank_range_add_finrank_ker
omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V] in
/-- The true Grassmann family restricted to a fixed subspace.
The rows on ker(T) are fixed, injective after choosing horizontal coordinates;
the residual variable block is an unrestricted matrix on range(T). -/
theorem reduce (H:S→ₗ[ℝ]Y) (T:S→ₗ[ℝ]Z) (Q:Y→ₗ[ℝ]V) (hq:Q.ker=T.ker.map H)
    (I:T.range→ₗ[ℝ]S) (hi:T.rangeRestrict.comp I=LinearMap.id) (A:Z→ₗ[ℝ]Y):
    let B:=H+A.comp T
    let M:=(Q.comp B).comp I
    Module.finrank ℝ B.range=Module.finrank ℝ M.range+Module.finrank ℝ Q.ker:=by
  intro B M
  have sub:Q.ker≤B.range:=by
    rw [hq];rintro y ⟨x,hx,rfl⟩;refine ⟨x,?_⟩
    change H x+A (T x)=H x
    rw [show T x=0 from hx,map_zero,add_zero]
  have van (x:S) (hx:T x=0):Q (B x)=0:=by
    apply show B x∈Q.ker → Q (B x)=0 from id
    rw [hq];use x;refine ⟨hx,?_⟩
    change H x=H x+A (T x);rw [hx,map_zero,add_zero]
  have right (z:T.range):T (I z)=z.val:=congrArg Subtype.val (LinearMap.congr_fun hi z)
  have eq:Q.comp B=M.comp T.rangeRestrict:=by
    apply LinearMap.ext;intro x
    have h₁:T (x-I (T.rangeRestrict x))=0:=by rw [map_sub,right];exact sub_self _
    have h₂:=van _ h₁
    rw [map_sub,map_sub,sub_eq_zero] at h₂;exact h₂
  rw [←rank_mod B Q sub,eq,LinearMap.range_comp_of_range_eq_top M T.range_rangeRestrict]
#print axioms rank_mod
#print axioms reduce
end ConditionalPowers.OriginalQuotientRank
