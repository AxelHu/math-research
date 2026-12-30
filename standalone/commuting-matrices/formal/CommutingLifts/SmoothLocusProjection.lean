module

public import CommutingLifts.SmoothLocusImage

/-!
# The first projection and the two linked pairs

For (a,b) in the six-matrix image, the first matrix a₁ has zero
corner. When a₁ vanishes outright we keep (a₂,a₂+b₃) and (a₃,a₃−b₂).
The same two changes of basis, S and S + U₁, work for both pairs.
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

def firstCut : Submodule K Six :=
  restrictedImage X Y Z W₀ ⊓ LinearMap.ker
    ((LinearMap.fst K E (E × E)).comp (LinearMap.fst K Trip Trip))

theorem first_zero_corner :
    (restrictedImage X Y Z W₀).map
      ((LinearMap.fst K E (E × E)).comp (LinearMap.fst K Trip Trip)) ≤
      LinearMap.ker (corner X) := by
  rintro _ ⟨_,⟨⟨v,U⟩,hv,rfl⟩,rfl⟩
  obtain ⟨u,_,S,rfl⟩ := (mem_motions X Y Z W₀).mp hv.1
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  change project X ((ad X S - X * U.1) (embed X x)) = 0
  rw [ad_apply,LinearMap.sub_apply,LinearMap.sub_apply,mul_apply_eq_comp,
    mul_apply_eq_comp,mul_apply_eq_comp,X_kernel,map_zero,map_sub,map_sub,
    quotient_X,quotient_X,map_zero,sub_zero,sub_zero]

def linkedPairs (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    ((End K V × End K V × End K V) × (End K V × End K V × End K V)) →ₗ[K]
      ((End K V × End K V) × (End K V × End K V)) where
  toFun z := ((z.1.2.1, z.1.2.1 + z.2.2.2), (z.1.2.2, z.1.2.2 - z.2.2.1))
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,add_sub_add_comm]
    rw [add_add_add_comm a.1.2.1 b.1.2.1 a.2.2.2 b.2.2.2]
    rfl
  map_smul' r a := by
    simp only [Prod.smul_fst,Prod.smul_snd,← smul_add,← smul_sub,RingHom.id_apply]
    rfl

def records : Submodule K Pairs :=
  (firstCut X Y Z W₀).map (linkedPairs K V)

def endData : Pairs →ₗ[K] EndPairs X where
  toFun z := ((plus X z.1.1,plus X z.2.1), (minus X z.1.2,minus X z.2.2))
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,map_add]; rfl
  map_smul' r a := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]; rfl

/-- A pair of matrices in which the left and right corrections use the
same U, with the second change of basis shifted by D. -/
def link (S D A U : E) : E × E :=
  (A + ad Y S - X * U, A + ad Y (S+D) - U * X)

theorem record_form {p : Pairs} (hp : p ∈ records X Y Z W₀) :
    ∃ u ∈ W₀, ∃ S : E, ∃ U : Trip, S * X = X * (S + U.1) ∧
      p = (link X Y S U.1 u.1 U.2.1, link X Z S U.1 u.2 U.2.2) := by
  obtain ⟨z,⟨hz,h₁⟩,rfl⟩ := hp
  obtain ⟨⟨v,U⟩,hv,rfl⟩ := hz
  obtain ⟨u,hu,S,rfl⟩ := (mem_motions X Y Z W₀).mp hv.1
  refine ⟨u,hu,S,U,?_,?_⟩
  · have e : ad X S - X * U.1 = 0 := LinearMap.mem_ker.mp h₁
    rw [ad_apply,sub_eq_zero,sub_eq_iff_eq_add] at e
    rw [e, mul_add, add_comm]
  · change ((u.1 + ad Y S - X * U.2.1,
        u.1 + ad Y S - X * U.2.1 + (ad Y U.1 - ad X U.2.1)),
      (u.2 + ad Z S - X * U.2.2,
        u.2 + ad Z S - X * U.2.2 - (ad X U.2.2 - ad Z U.1))) = _
    unfold link
    rw [map_add, map_add, ad_apply X U.2.1, ad_apply X U.2.2]
    exact Prod.ext (Prod.ext rfl (by change _ + _ = _ - _; abel))
      (Prod.ext rfl (by change _ - _ = _ - _; abel))

end
end CommutingLifts.SmoothLocus
