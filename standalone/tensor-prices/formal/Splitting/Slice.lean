module
public import Splitting.Cuts

/-!
# The quotient of the layer at a fixed height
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

/-- Coordinate projections used to recover the second-digit block. -/
def select (u : I → Prop) [DecidablePred u] : (I → R) →ₗ[R] (I → R) where
  toFun x i := if u i then x i else 0
  map_add' x y := by ext i; by_cases h : u i <;> simp [h]
  map_smul' a x := by ext i; by_cases h : u i <;> simp [h]

def atHeight (r : ℕ) : (I → R) →ₗ[R] (I → R) := select fun i => P.h i = r

def slice (r : ℕ) : (I → R) →ₗ[R] (I → R) :=
  select fun i => P.h i = r ∧ 3 ≤ P.a i ∧ 5 ≤ P.b i

omit [Fintype I] [DecidableEq I] in
lemma height_apply (r : ℕ) (v : (I → R)) (i : I) :
    P.atHeight r v i = if P.h i = r then v i else 0 := rfl

omit [Fintype I] [DecidableEq I] in
lemma slice_apply (r : ℕ) (v : (I → R)) (i : I) :
    P.slice r v i = if P.h i = r ∧ 3 ≤ P.a i ∧ 5 ≤ P.b i then v i else 0 := rfl

/-- The two ambiguity flags and the lower layers vanish in the slice. -/
lemma ambiguity_zero {r : ℕ} {x : (I → R)} (hx : x ∈ P.ambiguity r) :
    P.slice r x = 0 := by
  obtain ⟨w,hw,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hz.1
  have hlow := (P.upper_mem_lower).mp hz.2
  ext i
  rw [slice_apply]
  split
  · rename_i h
    have h1 := ha.1 i (by unfold left; omega)
    have h2 := hb i (by unfold right; omega)
    simp only [Pi.add_apply,P.upper_top hlow i (by omega),h1,h2,hc i (by omega),
      add_zero,Pi.zero_apply]
  · rfl

/-- Conversely the lower sites and the first two cuts account for
every part of the layer outside the slice. -/
lemma sub_slice {r : ℕ} {x : (I → R)} (hx : x ∈ P.lower (r+1)) :
    x - P.slice r x ∈ P.ambiguity r := by
  let a (i : I) := if P.h i = r ∧ P.a i < 3 then x i else 0
  let b (i : I) := if P.h i = r ∧ 3 ≤ P.a i ∧ P.b i < 5 then x i else 0
  have ha : a ∈ P.first (r+3) ⊓ P.lower (r+1) := by
    constructor
    · intro i hi
      unfold a
      unfold left at hi
      exact ite_eq_right (by omega)
    · intro i hi
      exact ite_eq_right (by omega)
  have hb : b ∈ P.lower (r+1) := by
    intro i hi
    exact ite_eq_right (by omega)
  have hc : P.upper b ∈ P.second (r+5) ⊓ P.lower (r+1) := by
    refine ⟨Submodule.mem_map.mpr ⟨b,?_,rfl⟩,(P.upper_mem_lower).mpr hb⟩
    intro i hi
    unfold right at hi
    exact ite_eq_right (by omega)
  refine Submodule.mem_sup.mpr ⟨a + P.upper b,
    Submodule.mem_sup.mpr ⟨a,ha,P.upper b,hc,rfl⟩,x - P.slice r x - (a + P.upper b),
    ?_,add_sub_cancel _ _⟩
  intro i hi
  rw [Pi.sub_apply,Pi.sub_apply,Pi.add_apply,P.upper_top hb i (by omega),slice_apply]
  by_cases h : P.h i = r
  · by_cases ht : 3 ≤ P.a i
    · by_cases hu : 5 ≤ P.b i
      · simp [a,b,h,ht,hu,not_lt.mpr ht,not_lt.mpr hu]
      · simp [a,b,h,ht,hu,not_lt.mpr ht,lt_of_not_ge hu]
    · simp [a,b,h,ht,lt_of_not_ge ht]
  · simp [a,b,h,hx i (by omega)]

lemma slice_mem {r : ℕ} {x : (I → R)} (hx : x ∈ P.joined r) : P.slice r x ∈ P.total r := by
  exact Submodule.mem_sup.mpr ⟨x,hx,-(x - P.slice r x), (P.ambiguity r).neg_mem
    (P.sub_slice hx.2), by rw [← sub_eq_add_neg,sub_sub_cancel]⟩

end System

end Lift

end
end PhasePrices.Splitting
