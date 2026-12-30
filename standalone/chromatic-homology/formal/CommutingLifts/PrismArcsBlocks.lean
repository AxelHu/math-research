module
public import CommutingLifts.PrismArcsQuadric

/-!
# A change of basis splits off the contractible pair in one step
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

variable (i : Bool)

theorem diff_add (a b : R × R) : p.diff i (a + b) = p.diff i a + p.diff i b :=
  (p.differential i R).map_add _ _

theorem diff_neg (z : R × R) : p.diff i (-z) = -p.diff i z :=
  (p.differential i R).map_neg _

theorem diff_sub (a b : R × R) : p.diff i (a - b) = p.diff i a - p.diff i b :=
  (p.differential i R).map_sub _ _

def block (z : p.Step × p.Step) : (R × R) × (R × R) × R × R :=
  let w := p.parts z
  let b := colY i w.2.2
  (colX i w.2.1 - b,b,w.1 + p.diff (!i) b)

def assemble (a b c : R × R) : p.Step × p.Step :=
  p.join (c - p.diff (!i) b) (-colX (!i) (a+b)) (-colY (!i) b)

theorem first_inverse (a : R × R) :
    colX i (-colX (!i) a) = a := by
  have h := colX_inv (!i) a
  rw [Bool.not_not] at h
  rw [colX_neg,h,neg_neg]

theorem second_inverse (a : R × R) :
    colY i (-colY (!i) a) = a := by
  have h := colY_inv (!i) a
  rw [Bool.not_not] at h
  rw [colY_neg,h,neg_neg]

@[simp] theorem block_assemble (a b c : R × R) :
    p.block i (p.assemble i a b c) = (a,b,c) := by
  simp [block, assemble, first_inverse, second_inverse]

@[simp] theorem assemble_block (z : p.Step × p.Step) :
    p.assemble i (p.block i z).1 (p.block i z).2.1 (p.block i z).2.2 = z := by
  simp [assemble,block,colX_inv,colY_inv]

theorem block_injective : Function.Injective (p.block i) := by
  intro a b h
  simpa using congrArg (fun t => p.assemble i t.1 t.2.1 t.2.2) h

@[simp] theorem block_zero : p.block i 0 = 0 := by
  cases i <;> simp [block,parts,colX,colY,diff]

theorem block_diff (z : p.Step × p.Step) :
    p.block (!i) (p.up.diff i z) =
      (-p.diff (!i) (p.block i z).1, -(p.block i z).2.2, 0) := by
  rw [← p.join_parts z,p.step_diff]
  have h := p.adjoint (!i)
  simp only [Bool.not_not] at h
  simp only [block,parts_join,colX_inv,colY_inv,Bool.not_not,
    diff_neg,diff_add,diff_sub,h]
  ext <;> simp <;> abel

variable (S : Type*) [CommRing S] [Algebra S R]

def reducePair : (p.Step × p.Step) →ₗ[S] R × R where
  toFun z := (p.block i z).1
  map_add' := by
    intros
    cases i <;> ext <;> simp [block,parts,colX,colY] <;> abel
  map_smul' := by
    intros
    cases i <;> ext <;> simp [block,parts,colX,colY,smul_add,smul_sub]

end Board

end PrismArcs

end
end CommutingLifts
