module
public import CommutingLifts.FusionCharactersInterval
public import Mathlib.Logic.Equiv.Defs

/-!
# Exact deletion with arbitrary additional conditions on all surviving vertices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Network

variable {ι : Type*}

/-- Any predicate on the surviving heights, in particular a fixed
terminal target or extra compatible edge constraints. -/
def Fiber (D : Option ι → Option ι → ℤ) (p : Option ι → ℤ) (Q : (ι → ℤ) → Prop) :=
  {u : Option ι → ℤ // Legal D p u ∧ Q (fun i => u (some i))}

def Next (D : Option ι → Option ι → ℤ) (p : Option ι → ℤ) (Q : (ι → ℤ) → Prop) :=
  {b : ℤ × (ι → ℤ) // (Allowed D b.1 ∧ Legal (cut D b.1) (fun i => p (some i)) b.2)
    ∧ Q b.2}

variable [Fintype ι] [Nonempty ι] {D : Option ι → Option ι → ℤ}
  {p : Option ι → ℤ} (Q : (ι → ℤ) → Prop)

omit [Fintype ι] [Nonempty ι] in
theorem restore (u : Option ι → ℤ) :
    insertValue (fun i => u (some i)) (u none) = u := by
  ext i
  cases i <;> rfl

def Closed.remove (u : Fiber D p Q) (hd : Closed D p) : Next D p Q := by
  let x := fun i => u.val (some i)
  have a : Legal D p (insertValue x (u.val none)) := by
    dsimp only [x]
    rw [restore]
    exact u.property.1
  have e := hd.recover a
  refine ⟨(index D x (u.val none), x), ?_, u.property.2⟩
  exact hd.rank_iff.mpr ⟨e.1, e.2.symm ▸ a⟩

def Closed.put (b : Next D p Q) (hd : Closed D p) : Fiber D p Q :=
  ⟨insertValue b.val.2 (leftEnd D b.val.2 + 2*b.val.1),
    (hd.rank_iff.mp b.property.1).2, b.property.2⟩

def deletion (hd : Closed D p) : Fiber D p Q ≃ Next D p Q where
  toFun := fun a => hd.remove Q a
  invFun := fun b => hd.put Q b
  left_inv := by
    intro a
    let x := fun i => a.val (some i)
    have e : Legal D p (insertValue x (a.val none)) := by
      dsimp only [x]
      rw [restore]
      exact a.property.1
    apply Subtype.ext
    change insertValue x (leftEnd D x + 2*index D x (a.val none)) = a.val
    rw [(hd.recover e).2]
    exact restore _
  right_inv := by
    intro b
    apply Subtype.ext
    change (index D b.val.2 (leftEnd D b.val.2 + 2*b.val.1), b.val.2) = b.val
    apply Prod.ext
    · dsimp only [index]
      omega
    · rfl

end Network

end FusionCharacters

end
end CommutingLifts
