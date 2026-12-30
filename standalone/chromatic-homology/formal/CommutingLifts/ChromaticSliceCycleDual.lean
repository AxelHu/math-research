module
public import CommutingLifts.ChromaticSliceCycleTest

/-!
# The natural dual of the exceptional higher group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {G : Graph V} {w : V → V → V → P} {i j k : V}

theorem Cycle.eval_tri (h : Cycle G w) (i j k : V) :
    h.descends.onCoker (tri G i j k) = w i j k := by
  have aux (x y : V) (hxy : x<y) (hxk : x ≠ k) (hyk : y ≠ k) :
      h.descends.onCoker (tri G x y k) = w x y k := by
    rw [tri, Descends.onCoker_cls]
    by_cases he : G x y
    · let e : Target G 2 1 := ⟨x, y, dot k 1, hxy, he, dot_ne hxk _, dot_ne hyk _,
        by simp⟩
      have hh := read_generator (cycleTest G w) e
      rw [cycleTest, Finsupp.linearCombination_single, one_smul] at hh
      refine hh.trans ?_
      change (∑ l, dot k 1 l • w x y l) = w x y k
      simp only [dot, weighted_dot, one_smul]
    have he' : ¬ G (min x y) (max x y) := by rwa [min_eq_left hxy.le, max_eq_right hxy.le]
    rw [read_absent _ he', h.absent _ _ _ he']
  by_cases hik : i=k
  · subst k; rw [tri_end,map_zero,h.end_left]
  by_cases hjk : j=k
  · subst k; rw [tri_end',map_zero,h.end_right]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact aux i j hij hik hjk
  · subst j; rw [tri_diag,map_zero,h.diag]
  · rw [tri_flip,h.flip i j]
    exact aux j i hij hjk hik

/-- Universal property, with arbitrary abelian targets. -/
theorem cycle_extend_iff :
    Cycle G w ↔ ∃! f : Coker G 2 1 →ₗ[ℤ] P, ∀ i j k, f (tri G i j k) = w i j k := by
  constructor
  · intro h
    refine ⟨h.descends.onCoker,h.eval_tri,?_⟩
    intro g hg
    apply sub_eq_zero.mp
    apply tri_ext
    intro i j k
    rw [LinearMap.sub_apply, hg, h.eval_tri, sub_self]
  · rintro ⟨f,hf,_⟩
    rw [show w = (fun i j k ↦ f (tri G i j k)) from funext fun i ↦
      funext fun j ↦ funext fun k ↦ (hf i j k).symm]
    exact (tri_cycle G).post f

/-- Kernel of the binary triangle-to-edge boundary, with symmetric
coordinates on triples. Equations involving a repeated vertex or
a missing edge force the corresponding coordinate to be zero. -/
def triangleCycles (G : Graph V) : Submodule (ZMod 2) (V → V → V → ZMod 2) where
  carrier := {w | Cycle G w}
  zero_mem' := by
    constructor <;> intros <;> simp
  add_mem' := by
    intro x y (hx : Cycle G x) (hy : Cycle G y)
    constructor
    · intro i j k; simp only [Pi.add_apply, hx.flip i j, hy.flip i j]
    · intro i j k; simp only [Pi.add_apply, hx.mid i j k, hy.mid i j k]
    · intro i k; simp [hx.diag,hy.diag]
    · intro i j k hn; simp [hx.absent _ _ _ hn, hy.absent _ _ _ hn]
    · intro i j k
      simp only [Pi.add_apply]
      rw [add_add_add_comm, hx.double, hy.double, zero_add]
    · intro i j; simp [sum_add_distrib,hx.boundary,hy.boundary]
  smul_mem' := by
    intro c x (hx : Cycle G x)
    constructor
    · intro i j k; simp only [Pi.smul_apply, hx.flip i j]
    · intro i j k; simp only [Pi.smul_apply, hx.mid i j k]
    · intro i k; simp [hx.diag]
    · intro i j k hn; simp [hx.absent _ _ _ hn]
    · intro i j k; simp only [Pi.smul_apply, ← smul_add, hx.double, smul_zero]
    · intro i j; simp only [Pi.smul_apply, ← Finset.smul_sum, hx.boundary, smul_zero]

def cycleRead (G : Graph V) :
    (Coker G 2 1 →ₗ[ℤ] ZMod 2) →+ triangleCycles G where
  toFun f := ⟨fun i j k ↦ f (tri G i j k), (tri_cycle G).post f⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def cycleDual (G : Graph V) :
    (Coker G 2 1 →ₗ[ℤ] ZMod 2) ≃+ triangleCycles G := by
  apply AddEquiv.ofBijective (cycleRead G)
  constructor
  · intro f g hfg
    apply sub_eq_zero.mp
    apply tri_ext
    intro i j k
    rw [LinearMap.sub_apply,sub_eq_zero]
    exact congrArg (fun t : triangleCycles G ↦ t.val i j k) hfg
  · rintro ⟨w,hw⟩
    have hc : Cycle G w := hw
    refine ⟨hc.descends.onCoker,Subtype.ext ?_⟩
    exact funext fun i ↦ funext fun j ↦ funext fun k ↦ hc.eval_tri i j k

end ChromaticSlice

end
end CommutingLifts
