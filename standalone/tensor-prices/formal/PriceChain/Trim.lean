module
public import PriceChain.Reduction

@[expose] public section

/-!
# An actual subspace carrying the reduced regular pencil

Take a complement of the radical on the active trajectories. Shift
followed by projection defines the successor there. Evaluation at
the initial position embeds this reduced space into the original
alphabet and realizes both prescribed forms by restriction.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

universe u v w

variable {K : Type u} [Field K] {X : Type v} [AddCommGroup X] [Module K X]
    {Y : Type w} [AddCommGroup Y] [Module K Y] {C D : Form K X} {n : ℕ}

structure Trim (C D : Form K X) (n : ℕ) (Y : Type w)
    [AddCommGroup Y] [Module K Y] where
  series : Series K Y
  op : End K Y
  regular : Regular series op n
  reduction : Reduction (moments C D n) series
  into : Y →ₗ[K] X
  injective : Function.Injective into
  first : ∀ x y, C (into x) (into y) = series 0 x y
  second : ∀ x y, D (into x) (into y) = series 1 x y

def tailMap (C D : Form K X) (n j : ℕ) : End K (active C D n) where
  toFun x := ⟨_,tail_mem x.property j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tail_pair (j k : ℕ) (x y : active C D n) :
    moments C D n k (tailMap C D n j x) y = moments C D n (k+j) x y := rfl

lemma left_unchanged {L : Submodule K (active C D n)}
    (hl : IsCompl L (LinearMap.ker (moments C D n 0))) (j : ℕ)
    (x y : active C D n) :
    moments C D n j (L.projection _ hl x) y = moments C D n j x y := by
  have h := LinearMap.mem_ker.mp (sub_projection_mem hl x)
  rw [map_sub,sub_eq_zero] at h
  have hh := LinearMap.congr_fun h.symm (tailMap C D n j y)
  rw [(moments_symm _ _ _ _).eq,tail_pair,Nat.zero_add,(moments_symm _ _ _ _).eq] at hh
  rw [hh,(moments_symm _ _ _ _).eq _ (tailMap _ _ _ _ _),tail_pair,Nat.zero_add,
    (moments_symm _ _ _ _).eq]

variable [FiniteDimensional K X]

theorem trim_exists (C D : Form K X) (n : ℕ) :
    ∃ (U : Type v) (_ : AddCommGroup U) (_ : Module K U) (_ : FiniteDimensional K U),
      Nonempty (Trim C D n U) := by
  obtain ⟨L,hl⟩ := (LinearMap.ker (moments C D n 0)).exists_isCompl
  let B : Series K L := fun j => (moments C D n j).restrict L
  let q := L.projectionOnto _ hl.symm
  let P := q.comp ((tailMap C D n 1).comp L.subtype)
  have hs (j : ℕ) : (B j).IsSymm :=
    ⟨fun x y => (moments_symm C D n j).eq x.val y.val⟩
  have hd := (residual_complement (moments_symm C D n 0) hl.symm).1.1
  have hq (j : ℕ) (x y : active C D n) : B j (q x) (q y) = moments C D n j x y := by
    change moments C D n j (L.projection _ hl.symm x) (L.projection _ hl.symm y) = _
    rw [left_unchanged,(moments_symm _ _ _ _).eq,left_unchanged,(moments_symm _ _ _ _).eq]
  have hp (j : ℕ) (x y : L) : B j (P x) y = B (j+1) x y := by
    change moments C D n j (L.projection _ hl.symm (tailMap C D n 1 x.val)) y.val = _
    rw [left_unchanged,tail_pair]
    rfl
  have hr : Regular B P n := by
    refine ⟨hs 0,hd,hp,?_,?_⟩
    · intro j x y
      rw [(hs j).eq,hp,(hs _).eq]
    intro j hj
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change C (x.val.val j) (y.val.val 0) = 0
    rw [x.val.property.1.stop j hj,map_zero]
    rfl
  let i := (point C D n 0).comp L.subtype
  have hi (x y : L) : C (i x) (i y) = B 0 x y := rfl
  refine ⟨L,inferInstance,inferInstance,inferInstance,
    ⟨⟨B,P,hr,⟨q,L.subtype,?_,hq,hd⟩,i,?_,hi,?_⟩⟩⟩
  · intro x
    exact Subtype.ext ((projection_eq_self_iff hl.symm x.val).mpr x.property)
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hr.sep
    intro y
    rw [← hi,hx,map_zero]
    rfl
  intro x y
  exact (x.val.property.1.step 0 (i y)).1

end
end PhasePrices.Chain
