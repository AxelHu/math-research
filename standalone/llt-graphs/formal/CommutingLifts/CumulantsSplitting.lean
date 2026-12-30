module
public import CommutingLifts.CumulantsLattice
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Integral splittings and arbitrary scalar extension
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Integral
open LinearMap TensorProduct

variable {U V W Z : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module.Free ℤ V] [Module.Free ℤ W] [Module.Free ℤ Z]
    [Module.Finite ℤ V] [Module.Finite ℤ W]
    (f : U →ₗ[ℤ] V) (g : V →ₗ[ℤ] W) (h : W →ₗ[ℤ] Z)

omit [Module.Free ℤ Z] [Module.Finite ℤ W] in
theorem retract (hf : Function.Exact f g) :
    ∃ j : V →ₗ[ℤ] U, ∀ v, g v = 0 → f (j v) = v := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  let p : V →ₗ[ℤ] V := LinearMap.id - t.comp g.rangeRestrict
  have hp (v : V) : p v ∈ f.range := by
    rw [← hf.linearMap_ker_eq,mem_ker]
    have he : g (t (g.rangeRestrict v)) = g v :=
      congrArg Subtype.val (LinearMap.congr_fun ht (g.rangeRestrict v))
    change g (v - t (g.rangeRestrict v)) = 0
    rw [map_sub,he,sub_self]
  refine ⟨s.comp (p.codRestrict _ hp),?_⟩
  intro v hv
  have he : f (s (p.codRestrict _ hp v)) = p v :=
    congrArg Subtype.val (LinearMap.congr_fun hs (p.codRestrict _ hp v))
  have hz : g.rangeRestrict v = 0 := Subtype.ext hv
  rw [LinearMap.comp_apply,he]
  change v - t (g.rangeRestrict v) = v
  rw [hz,map_zero,sub_zero]

theorem split (hf : Function.Exact f g) (hg : Function.Exact g h) :
    ∃ a : V →ₗ[ℤ] U, ∃ b : W →ₗ[ℤ] V, f.comp a + b.comp g = LinearMap.id := by
  obtain ⟨j,hj⟩ := retract f g hf
  obtain ⟨b,hb⟩ := retract g h hg
  refine ⟨j.comp (LinearMap.id - b.comp g),b,?_⟩
  ext v
  have hz : g (v - b (g v)) = 0 := by
    rw [map_sub,hb _ ((hg _).mpr ⟨v,rfl⟩),sub_self]
  change f (j (v - b (g v))) + b (g v) = v
  rw [hj _ hz,sub_add_cancel]

theorem extend (hf : Function.Exact f g) (hg : Function.Exact g h) (A : Type*) [CommRing A] :
    Function.Exact (f.baseChange A) (g.baseChange A) := by
  obtain ⟨a,b,hb⟩ := split f g h hf hg
  have hs := congrArg (LinearMap.baseChange A) hb
  rw [baseChange_add,baseChange_comp,baseChange_comp,baseChange_id] at hs
  have he : g.comp f = 0 := LinearMap.ext (fun v => (hf _).mpr ⟨v,rfl⟩)
  have hz := congrArg (LinearMap.baseChange A) he
  rw [baseChange_comp,baseChange_zero] at hz
  intro v
  constructor
  · intro hv
    refine ⟨a.baseChange A v,?_⟩
    simpa only [LinearMap.add_apply,comp_apply,hv,map_zero,add_zero,id_apply] using
      LinearMap.congr_fun hs v
  · rintro ⟨u,rfl⟩
    exact LinearMap.congr_fun hz u


omit [Module.Free ℤ W] [Module.Free ℤ Z] [Module.Finite ℤ W] in
theorem quotient [Module.Free ℤ (V ⧸ f.range)] (A : Type*) [CommRing A] :
    ∃ e : ((A ⊗[ℤ] V) ⧸ (f.baseChange A).range) ≃ₗ[A] A ⊗[ℤ] (V ⧸ f.range),
      ∀ v, e (Submodule.Quotient.mk v) = f.range.mkQ.baseChange A v := by
  let q := f.range.mkQ
  have hf : Function.Exact f q := exact_iff.mpr (Submodule.ker_mkQ _)
  have hq : Function.Exact q (0 : (V ⧸ f.range) →ₗ[ℤ] ℤ) :=
    exact_iff.mpr (by rw [ker_zero,Submodule.range_mkQ])
  have hk := (extend f q _ hf hq A).linearMap_ker_eq
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective f.range.range_mkQ
  have he := congrArg (LinearMap.baseChange A) hs
  rw [baseChange_comp, baseChange_id] at he
  have hon : Function.Surjective (q.baseChange A) :=
    fun y => ⟨s.baseChange A y,LinearMap.congr_fun he y⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans
    ((q.baseChange A).quotKerEquivOfSurjective hon),?_⟩
  intro v
  rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,quotKerEquivOfSurjective_apply_mk]

end Integral

end Cumulants

end
end CommutingLifts
