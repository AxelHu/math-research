module
public import CommutingLifts.CumulantsOrientation

/-!
# Shifted inventories of Young fixed spaces, with the unavailable terms set to zero
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

open Virtual
variable {p q : Perm (Fin n) → Prop}

open Stock Module

/-- The inventory specified by σ, if it exists. -/
def readout {R : Type*} [Zero R] (a : Fin n → ℕ) (f : (V → Fin n) → R)
    (σ : Perm (Fin n)) : R :=
  if e : Nonempty (Labelings V a σ) then f (Classical.choice e).val else 0

abbrev Available (V : Type*) [Fintype V] (a : Fin n → ℕ) (p : Perm (Fin n) → Prop) :=
  {σ : {σ // p σ} // Nonempty (Labelings V a σ.val)}

def index (x : Signed V a p) : Available V a p := ⟨x.1,⟨x.2⟩⟩

def repWord (i : Available V a p) : Signed V a p := ⟨i.val,Classical.choice i.property⟩

theorem acts (x : Signed V a p) :
    ∃ g, (action V a p).act (repWord (index x)) g = x := by
  let w := (repWord (index x)).2
  have h : freq w.val = freq x.2.val := by
    funext i
    exact Nat.add_right_cancel ((w.property i).trans (x.2.property i).symm)
  obtain ⟨g,hg⟩ := same _ _ h
  exact ⟨g,signed_ext rfl hg⟩

theorem stabilizer (i : Available V a p) (g : Perm V) :
    g ∈ young (repWord i).2.val ↔ (action V a p).act (repWord i) g = repWord i :=
  ⟨fun e => signed_ext rfl (funext e),fun e v => congrArg (fun x => x.2.val v) e⟩

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (μ : Perm V →* Module.End K M)

def rank (μ : Perm V →* Module.End K M) (w : V → Fin n) : ℤ :=
  finrank K (Schur.fixed μ (young w))

theorem by_rank (a : Fin n → ℕ) (p : Perm (Fin n) → Prop) [Module.Finite K M] :
    pairing ((action V a p).perm K) μ =
      ∑ σ : {σ // p σ}, readout a (rank μ) σ.val := by
  rw [RightSet.by_orbits _ μ index repWord (fun _ => rfl) (fun _ _ => rfl)
    acts (fun i => young (repWord i).2.val) stabilizer]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : {σ // p σ} =>
    Nonempty (Labelings V a i.val))]
  rw [sum_eq_zero (s := univ (α := {i : {σ // p σ} // ¬Nonempty (Labelings V a i.val)}))
    (f := fun i => readout a (rank μ) i.val.val) (fun i _ => dite_eq_right i.property),add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [readout,dite_eq_left i.property]
  rfl

end Alternant

end Cumulants

end
end CommutingLifts
