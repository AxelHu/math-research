module
public import CommutingLifts.PrismArcsSyzygy

/-!
# An actual linear equivalence with the kernel of the central homology map
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

variable (S : Type*) [CommRing S] [Algebra S R]

def cycles : Submodule S (R × R) :=
  ((LinearMap.mulLeft S p.x).coprod (LinearMap.mulLeft S p.y)).ker

theorem cycles_mem (a : R × R) : a ∈ p.cycles S ↔ p.x * a.1 + p.y * a.2 = 0 := Iff.rfl

def toOverlap : p.cycles S →ₗ[S] (p.T S).hi where
  toFun a := ⟨p.x * a.val.1, by
    rw [T_hi]
    refine ⟨⟨_,rfl⟩,⟨-a.val.2,?_⟩⟩
    linear_combination - ((p.cycles_mem S a).mp a.property)⟩
  map_add' := by intros; apply Subtype.ext; simp [mul_add]
  map_smul' := by intros; apply Subtype.ext; simp

def toCenter : p.cycles S →ₗ[S] (p.W S).hi where
  toFun a := ⟨p.V * a.val.1 - (p.x + p.A) * a.val.2,
    p.syzygy_center S _ _ a.property⟩
  map_add' := by intros; apply Subtype.ext; simp [mul_add]; abel
  map_smul' := by intros; apply Subtype.ext; simp [smul_sub]

def getT := (p.T S).cls.comp (p.toOverlap S)
def getW := (p.W S).cls.comp (p.toCenter S)

theorem getT_onto : Function.Surjective (p.getT S) := by
  intro z
  obtain ⟨a,rfl⟩ := (p.T S).onto z
  obtain ⟨⟨g,hg⟩,⟨h,hh⟩⟩ := (p.T_hi S _).mp a.property
  have he : (g,-h) ∈ p.cycles S := by simp [cycles_mem,hg,hh]
  refine ⟨⟨(g,-h),he⟩,?_⟩
  apply congrArg (p.T S).cls
  exact Subtype.ext hg

theorem same_kernel (sur : Function.Surjective (p.up.centralMap S)) :
    (p.getT S).ker = (p.getW S).ker := by
  ext a
  rw [LinearMap.mem_ker,LinearMap.mem_ker,getT,getW,
    LinearMap.comp_apply,LinearMap.comp_apply,Cell.exact,Cell.exact]
  exact ⟨p.syzygy_lo S _ _ a.property,p.syzygy_injective S sur _ _ a.property⟩

theorem exact_center : (p.getW S).range = (p.centralMap S).ker := by
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    rw [getW,LinearMap.comp_apply,centralMap_cls,Cell.exact,hom_lo]
    refine ⟨a.val,?_⟩
    have h := (p.cycles_mem S _).mp a.property
    ext
    · rfl
    · change -p.x * a.val.1 - p.y * a.val.2 = 0
      linear_combination -h
  · intro hz
    obtain ⟨a,rfl⟩ := (p.W S).onto z
    rw [centralMap_cls, Cell.exact,hom_lo] at hz
    obtain ⟨⟨g,h⟩,e⟩ := hz
    have hs := congrArg Prod.snd e
    change -p.x * g - p.y * h = 0 at hs
    have he : (g,h) ∈ p.cycles S := by
      rw [cycles_mem]
      dsimp only
      linear_combination -hs
    refine ⟨⟨(g,h),he⟩,?_⟩
    apply congrArg (p.W S).cls
    exact Subtype.ext (congrArg Prod.fst e)

def kernelEquiv (sur : Function.Surjective (p.up.centralMap S)) :
    (p.T S).Space ≃ₗ[S] (p.centralMap S).ker :=
  ((p.getT S).quotKerEquivOfSurjective (p.getT_onto S)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (p.same_kernel S sur)).trans
      ((p.getW S).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (p.exact_center S))))

end Board

end PrismArcs

end
end CommutingLifts
