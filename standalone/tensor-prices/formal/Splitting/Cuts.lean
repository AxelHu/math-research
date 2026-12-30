module
public import Splitting.BasisPair
public import Splitting.Sites

/-!
# Two exact partition flags in a common triangular basis
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

namespace System
open Sites
variable {ι : Type*} [Finite ι] [Fintype I] [DecidableEq I] (P : System I R)

/-- The strictly increasing cuts associated with a list of absolute indices. -/
def cut (f : I → ℕ) (d : ℕ) : Submodule R (I → R) where
  carrier := {x | ∀ i, d ≤ f i → x i = 0}
  add_mem' hx hy i h := by rw [Pi.add_apply, hx i h, hy i h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx i h := by rw [Pi.smul_apply, hx i h, smul_zero]

/-- The unweighted change of basis. -/
def upper : (I → R) →ₗ[R] (I → R) := LinearMap.id + Matrix.toLin' P.L

def lower (d : ℕ) : Submodule R (I → R) := cut P.h d
def first (d : ℕ) : Submodule R (I → R) := cut P.left d
def second (d : ℕ) : Submodule R (I → R) := (cut P.right d).map P.upper

/-- The two chains are partition modules in site coordinates, and each
height cut is supported on a subset of the sites. -/
structure Presentation (E : (I → R) ≃ₗ[R] (ι → R)) : Prop where
  heights : ∀ d, IsFace ((P.lower d).map E.toLinearMap)
  one : ∀ d, IsPartition ((P.first d).map E.toLinearMap)
  two : ∀ d, IsPartition ((P.second d).map E.toLinearMap)

lemma upper_apply (x : (I → R)) (i : I) : P.upper x i = x i + ∑ j, P.L i j * x j := by
  rfl

/-- At the top supported height the two coordinates coincide. -/
lemma upper_top {d : ℕ} {x : (I → R)} (hx : x ∈ P.lower d) (i : I)
    (hi : d ≤ P.h i + 1) : P.upper x i = x i := by
  rw [upper_apply]
  refine add_eq_left.mpr (sum_eq_zero ?_)
  intro j _
  by_cases h : P.L i j = 0
  · rw [h,zero_mul]
  have hj := P.strict i j h
  rw [hx j (by omega),mul_zero]

lemma upper_mem_lower {d : ℕ} {x : (I → R)} : P.upper x ∈ P.lower d ↔ x ∈ P.lower d := by
  classical
  constructor
  · intro hx i hi
    by_contra hn
    let s := univ.filter fun j => x j ≠ 0
    obtain ⟨m,hm,hmax⟩ := exists_max_image s P.h ⟨i, mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    have ht : x ∈ P.lower (P.h m + 1) := by
      intro j hj
      by_contra hn'
      have := hmax j (mem_filter.mpr ⟨mem_univ _,hn'⟩)
      omega
    have hmi := hmax i (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact (mem_filter.mp hm).2 ((P.upper_top ht m le_rfl).symm.trans (hx m (hi.trans hmi)))
  · intro hx i hi
    rw [P.upper_top hx i (by omega),hx i hi]

omit [Fintype I] [DecidableEq I] in
lemma first_lower {d : ℕ} : P.first d ≤ P.lower d := by
  intro x hx i hi
  exact hx i (hi.trans (Nat.le_add_right _ _))

/-- All differences of completions of a common vector at height `r+1`.
The differences must be supported at heights at most `r`. -/
def joined (r : ℕ) : Submodule R (I → R) :=
  (P.first (r+2) ⊔ P.second (r+4)) ⊓ P.lower (r+1)

/-- All ambiguities invisible in the quotient at height `r`. -/
def ambiguity (r : ℕ) : Submodule R (I → R) :=
  (P.first (r+3) ⊓ P.lower (r+1)) ⊔ (P.second (r+5) ⊓ P.lower (r+1)) ⊔ P.lower r

def total (r : ℕ) : Submodule R (I → R) := P.joined r ⊔ P.ambiguity r

variable {P} {E : (I → R) ≃ₗ[R] (ι → R)}

lemma Presentation.total (s : P.Presentation E) (r : ℕ) :
    IsPartition ((P.total r).map E.toLinearMap) := by
  have he : Function.Injective E.toLinearMap := E.injective
  simp only [System.total, System.joined, System.ambiguity, Submodule.map_sup, Submodule.map_inf _ he]
  exact (((s.one _).sup (s.two _)).restrict (s.heights _)).sup
    ((((s.one _).restrict (s.heights _)).sup ((s.two _).restrict (s.heights _))).sup
      (s.heights _).isPartition)

theorem Presentation.project (s : P.Presentation E) (r : ℕ) :
    ∃ g : (I → R) →ₗ[R] (I → R), (∀ x, g x ∈ P.total r) ∧ ∀ x ∈ P.total r, g x = x := by
  obtain ⟨g,hg,hfix⟩ := (s.total r).projector
  refine ⟨E.symm.toLinearMap ∘ₗ g ∘ₗ E.toLinearMap, ?_, ?_⟩
  · intro x
    obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp (hg (E x))
    change E.symm (g (E x)) ∈ P.total r
    rw [← he,LinearEquiv.coe_toLinearMap,E.symm_apply_apply]
    exact hz
  · intro x hx
    have he : E x ∈ (P.total r).map E.toLinearMap := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
    change E.symm (g (E x)) = x
    rw [hfix _ he,E.symm_apply_apply]

end System

end Lift

end
end PhasePrices.Splitting
