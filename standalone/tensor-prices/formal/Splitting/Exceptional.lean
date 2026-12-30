module
public import Splitting.Slice

/-!
# The exact image of the second-digit matrix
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

/-- All exceptional blocks, padded by zeros to use the two full bases. -/
def exceptional : (I → R) →ₗ[R] (I → R) := Matrix.toLin' P.special

def source (r : ℕ) : (I → R) →ₗ[R] (I → R) :=
  select fun i => P.h i = r+1 ∧ P.kind 0 2 i

omit [Fintype I] [DecidableEq I] in
lemma source_apply (r : ℕ) (x : (I → R)) (i : I) :
    P.source r x i = if P.h i = r+1 ∧ P.kind 0 2 i then x i else 0 := rfl

lemma exceptional_apply (x : (I → R)) (i : I) :
    P.exceptional x i = ∑ j, P.special i j * x j := rfl

/-- The height slice of the output is computed from just the matching
column block, on the original coefficient ring. -/
lemma exceptional_source (r : ℕ) (x : (I → R)) :
    P.exceptional (P.source r x) = P.atHeight r (P.exceptional x) := by
  ext i
  rw [height_apply,exceptional_apply,exceptional_apply]
  split
  · rename_i hi
    apply sum_congr rfl
    intro j _
    by_cases hz : P.special i j = 0
    · simp [hz]
    obtain ⟨_,h₂,hh,_⟩ := P.special_ne hz
    simp [source_apply,hi,h₂,hh]
  · rename_i hi
    apply sum_eq_zero
    intro j _
    by_cases hz : P.special i j = 0
    · simp [hz]
    obtain ⟨_,_,hh,_⟩ := P.special_ne hz
    simp [source_apply,hi,hh]

lemma exceptional_at (r : ℕ) (x : (I → R)) :
    P.slice r (P.atHeight r (P.exceptional x)) = P.atHeight r (P.exceptional x) := by
  ext i
  simp only [height_apply,slice_apply]
  by_cases h : P.h i = r ∧ 3 ≤ P.a i ∧ 5 ≤ P.b i
  · simp [h]
  rw [ite_eq_right h]
  split
  · rename_i hi
    rw [exceptional_apply]
    symm
    apply sum_eq_zero
    intro j _
    have hz : P.special i j = 0 := by
      by_contra hn
      obtain ⟨⟨ha,hb⟩,_⟩ := P.special_ne hn
      omega
    rw [hz,zero_mul]
  · rfl

omit [Fintype I] [DecidableEq I] in
lemma source_first (r : ℕ) (x : (I → R)) : P.source r x ∈ P.first (r+2) := by
  intro i hi
  unfold left at hi
  rw [source_apply,ite_eq_right (by unfold kind; omega)]

omit [Fintype I] [DecidableEq I] in
lemma source_second (r : ℕ) (x : (I → R)) :
    P.source r x ∈ cut (R := R) P.right (r+4) := by
  intro i hi
  unfold right at hi
  rw [source_apply,ite_eq_right (by unfold kind; omega)]

/-- Taking the two completions with the same coefficients on the
source block realizes an element of the join. -/
lemma source_joined (r : ℕ) (x : (I → R)) :
    -(P.source r x) + P.upper (P.source r x) ∈ P.joined r := by
  have ht : P.source r x ∈ P.lower (r+2) := by
    intro i hi
    rw [source_apply,ite_eq_right (by omega)]
  constructor
  · exact Submodule.mem_sup.mpr ⟨_,(P.first _).neg_mem (P.source_first r x),_,
      Submodule.mem_map.mpr ⟨P.source r x,P.source_second r x,rfl⟩,rfl⟩
  · intro i hi
    rw [Pi.add_apply,Pi.neg_apply,upper_top _ ht i (by omega),neg_add_cancel]

/-- If a pair of completions agrees at the top height, then the
second coefficient vector is supported up to that height. -/
lemma completion_top {r : ℕ} {a b : (I → R)} (ha : a ∈ P.first (r+2))
    (he : a + P.upper b ∈ P.lower (r+1)) :
    b ∈ P.lower (r+2) ∧ ∀ i, P.h i = r+1 → a i + b i = 0 := by
  have hb : b ∈ P.lower (r+2) := by
    apply (P.upper_mem_lower).mp
    intro i hi
    have ht := he i (by omega)
    rwa [Pi.add_apply,P.first_lower ha i hi,zero_add] at ht
  refine ⟨hb, ?_⟩
  intro i hi
  have ht := he i (by omega)
  rwa [Pi.add_apply,P.upper_top hb i (by omega)] at ht

/-- Exact zeros in the transition rule out all but 02 → 35. -/
lemma completion_entry {r : ℕ} {a b : (I → R)} (ha : a ∈ P.first (r+2))
    (hb : b ∈ cut (R := R) P.right (r+4))
    (he : a + P.upper b ∈ P.lower (r+1)) {i : I}
    (hi : P.h i = r ∧ 3 ≤ P.a i ∧ 5 ≤ P.b i) (j : I) :
    P.L i j * b j = P.special i j * b j := by
  by_cases hz : P.L i j = 0
  · simp [special,hz]
  by_cases ht : b j = 0
  · simp [ht]
  obtain ⟨hk,hs⟩ := P.completion_top ha he
  have hn := P.strict i j hz
  have hinc := P.inc i j hz
  have hh : P.h j = r+1 := by
    by_contra hne
    exact ht (hk j (by omega))
  have hj : P.b j ≤ 2 := by
    by_contra hne
    exact ht (hb j (by unfold right; omega))
  have hj' : P.a j = 0 := by
    by_contra hne
    have := hs j hh
    rw [ha j (by unfold left; omega),zero_add] at this
    exact ht this
  have hbound := P.bound i
  have hcond : P.kind 3 5 i ∧ P.kind 0 2 j ∧ P.h j = P.h i + 1 := by
    unfold kind
    omega
  simp [special,hcond]

/-- The image of the differences of matched completions under the
layer quotient is precisely the image of the exceptional block. -/
lemma completion_slice {r : ℕ} {a b : (I → R)} (ha : a ∈ P.first (r+2))
    (hb : b ∈ cut (R := R) P.right (r+4))
    (he : a + P.upper b ∈ P.lower (r+1)) :
    P.slice r (a + P.upper b) = P.atHeight r (P.exceptional b) := by
  rw [← exceptional_at]
  ext i
  rw [slice_apply,slice_apply]
  split
  · rename_i hi
    rw [Pi.add_apply,ha i (by unfold left; omega),zero_add,upper_apply,
      hb i (by unfold right; omega),zero_add,height_apply,ite_eq_left hi.1,exceptional_apply]
    exact sum_congr rfl fun j _ => P.completion_entry ha hb he hi j
  · rfl

lemma exceptional_total (r : ℕ) (x : (I → R)) :
    P.atHeight r (P.exceptional x) ∈ P.total r := by
  have hm := P.source_joined r x
  have hs := P.completion_slice ((P.first _).neg_mem (P.source_first r x))
    (P.source_second r x) hm.2
  rw [P.exceptional_source] at hs
  have hh : P.atHeight r (P.atHeight r (P.exceptional x)) =
      P.atHeight r (P.exceptional x) := by
    ext i
    by_cases h : P.h i = r <;> simp [height_apply,h]
  rw [hh] at hs
  rw [← hs]
  exact P.slice_mem hm

lemma slice_image {r : ℕ} {x : (I → R)} (hx : x ∈ P.total r) :
    P.slice r x ∈ P.exceptional.range := by
  obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,P.ambiguity_zero hu,add_zero]
  obtain ⟨hj,hl⟩ := hv
  obtain ⟨a,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp hj
  obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hz
  exact ⟨P.source r b,(P.exceptional_source r b).trans (P.completion_slice ha hb hl).symm⟩

end System

end Lift

end
end PhasePrices.Splitting
