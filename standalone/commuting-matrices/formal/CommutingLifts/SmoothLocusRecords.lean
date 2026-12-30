module

public import CommutingLifts.SmoothLocusProjection

/-!
# Simultaneous end data of the two linked pairs

After the first projection is zero the linked pairs are maps of
two-term complexes. Their four induced maps belong to B, using a
single element of W₀. The kernel of this last observation lies in
the product of two copies of the transfer image.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

local notation "Trip" => (E × E × E)

variable (X Y Z : Module.End K V)
local notation "Six" => (Trip × Trip)
local notation "Pairs" => ((E × E) × (E × E))

variable (W₀ : Submodule K (Module.End K V × Module.End K V))

private theorem link_spec {X Y S D A : E} (U : E)
    (hS : S * X = X * (S + D)) (hY : Y * X = X * Y) (hA : ad X A = 0) :
    let p := link X Y S D A U
    p.1 * X = X * p.2 ∧
    plus X p.1 = plus X A + ad (plus X Y) (plus X S) ∧
    minus X p.2 = minus X A + ad (minus X Y) (minus X (S+D)) := by
  have hcomm : ad Y S * X = X * ad Y (S+D) := by
    rw [ad_apply,ad_apply,sub_mul,mul_sub,mul_assoc,hY,← mul_assoc,hS,
      mul_assoc Y S,hS,← mul_assoc Y X,hY,mul_assoc X Y,mul_assoc X (S+D)]
  change (A + ad Y S - X * U) * X = X * (A + ad Y (S+D) - U * X) ∧
    plus X (A + ad Y S - X * U) = _ ∧ minus X (A + ad Y (S+D) - U * X) = _
  refine ⟨?_,?_,?_⟩
  · rw [ad_apply, sub_eq_zero] at hA
    rw [sub_mul,add_mul,hcomm,hA,mul_sub,mul_add,mul_assoc]
  · rw [map_sub,plus_vanish,sub_zero,map_add,ad_apply,ad_apply,map_sub,
      plus_mul hS,plus_mul hY]
  · rw [map_sub,minus_vanish,sub_zero,map_add,ad_apply,ad_apply,map_sub,
      minus_mul hY,minus_mul hS]

theorem record_limits (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hW : FixedTangent X Y Z W₀) {p : Pairs} (hp : p ∈ records X Y Z W₀) :
    endData X p ∈ endMotions X Y Z W₀ ∧
      p.1.1 * X = X * p.1.2 ∧ p.2.1 * X = X * p.2.2 := by
  obtain ⟨u,hu,S,U,hS,rfl⟩ := record_form X Y Z W₀ hp
  obtain ⟨hy,hz,_⟩ := hW u hu
  obtain ⟨eY,aY,bY⟩ := link_spec U.2.1 hS hxy.symm hy
  obtain ⟨eZ,aZ,bZ⟩ := link_spec U.2.2 hS hxz.symm hz
  refine ⟨?_,eY,eZ⟩
  change ((plus X (link X Y S U.1 u.1 U.2.1).1,plus X (link X Z S U.1 u.2 U.2.2).1),
    (minus X (link X Y S U.1 u.1 U.2.1).2,minus X (link X Z S U.1 u.2 U.2.2).2)) ∈ _
  rw [aY,aZ,bY,bZ]
  exact ends_mem X Y Z W₀ u hu (plus X S) (minus X (S + U.1))

theorem record_kernel (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hW : FixedTangent X Y Z W₀) :
    records X Y Z W₀ ⊓ LinearMap.ker (endData X) ≤
      (LinearMap.range (transfer X)).prod (LinearMap.range (transfer X)) := by
  intro p hp
  obtain ⟨_,eY,eZ⟩ := record_limits X Y Z W₀ hxy hxz hW hp.1
  have he : ((plus X p.1.1,plus X p.2.1),(minus X p.1.2,minus X p.2.2)) =
      ((0,0),(0,0)) := LinearMap.mem_ker.mp hp.2
  obtain ⟨a,b⟩ := Prod.mk.inj he
  obtain ⟨aY,aZ⟩ := Prod.mk.inj a
  obtain ⟨bY,bZ⟩ := Prod.mk.inj b
  exact ⟨transfer_of_zero_ends eY aY bY,transfer_of_zero_ends eZ aZ bZ⟩

theorem record_dimension [FiniteDimensional K V]
    (hxy : X * Y = Y * X) (hxz : X * Z = Z * X) (hW : FixedTangent X Y Z W₀) :
    finrank K (records X Y Z W₀) ≤
      finrank K (endMotions X Y Z W₀) + 2 * finrank K (LinearMap.range (transfer X)) := by
  have hm : (records X Y Z W₀).map (endData X) ≤ endMotions X Y Z W₀ := by
    rintro _ ⟨p,hp,rfl⟩
    exact (record_limits X Y Z W₀ hxy hxz hW hp).1
  have he := Submodule.finrank_mono hm
  have hk := Submodule.finrank_mono (record_kernel X Y Z W₀ hxy hxz hW)
  rw [dim_product] at hk
  rw [← dim_restrict (endData X) (records X Y Z W₀)]
  omega

end
end CommutingLifts.SmoothLocus
