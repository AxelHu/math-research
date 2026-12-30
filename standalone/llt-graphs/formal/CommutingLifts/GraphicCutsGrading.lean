module
public import CommutingLifts.GraphicCutsCoefficients
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The cut basis is finite and homogeneous in the recursive degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift

open MvPolynomial

variable {K E : Type*} [CommRing K] [DecidableEq E]

def weight : (n : ℕ) → Orders n → ℕ
  | 0, _ => 0
  | n+1, u => u.1 + weight n u.2

attribute [local instance] labels

theorem active_count (n : ℕ) (B : Square (Labels n)) (P : Labels n → Finset E)
    (u : Orders n) (h : Paths B P) (hu : Reads n B u) : #(active P) = weight n u := by
  induction n with
  | zero =>
    have he : P () = ∅ := card_eq_zero.mp ((h.depth ()).trans hu)
    have ha : active P = ∅ := by
      ext e
      rw [active_mem, iff_false_intro (notMem_empty _), iff_false]
      rintro ⟨⟨⟩,hm⟩
      simp [he] at hm
    rw [ha]
    rfl
  | succ n ih =>
    obtain ⟨⟨a,g⟩,hu⟩ := hu
    have hs : active (previous P) ⊆ active P := by
      intro e he
      obtain ⟨i,hi⟩ := active_mem.mp he
      exact active_mem.mpr ⟨some i,hi⟩
    have eq := card_sdiff_add_card_eq_card hs
    rw [singleton_count h g, ih _ _ _ h.previous hu] at eq
    exact eq.symm

theorem homogeneous_linear (n : ℕ) (c : Labels n → K) : (linear n c).IsHomogeneous 1 := by
  induction n with
  | zero => exact isHomogeneous_zero _ K 1
  | succ n ih =>
    rw [linear]
    apply IsHomogeneous.add
    · exact (isHomogeneous_C _ _).mul (isHomogeneous_X K _)
    · exact (ih (fun i => c (some i))).rename_isHomogeneous (f := some)

theorem homogeneous {n : ℕ} {L : Square (Labels n)} (hs : Sym L) (u : Index n L) :
    (poly K hs u).IsHomogeneous (weight n u.val) := by
  obtain ⟨t,g⟩ := shape_spec hs u
  rw [← active_count _ _ _ _ t.toTree.paths g]
  unfold poly product
  simpa using IsHomogeneous.prod (active (path (shape hs u)))
    (fun e => linear n (flag K (path (shape hs u)) e)) (fun _ => 1)
    (fun _ _ => homogeneous_linear _ _)

instance finiteIndex (n : ℕ) (L : Square (Labels n)) : Finite (Index n L) := by
  induction n with
  | zero =>
    change Finite {u : Unit // _}
    infer_instance
  | succ n ih =>
    let T := {k : ℕ // legal L k}
    let r := L none (some (base n))
    let emb : T → Fin (r+1) := fun k => ⟨k.val, Nat.lt_succ_of_le (k.property (base n))⟩
    let _ : Finite T := Finite.of_injective emb (fun _ _ e => Subtype.ext (congrArg Fin.val e))
    let S := fun k : T => Index n (project L k.val)
    let _ : Fintype T := Fintype.ofFinite T
    let _ : ∀ k, Fintype (S k) := fun k => @Fintype.ofFinite (S k) (ih (project L k.val))
    let f : (Σ k, S k) → Index (n+1) L :=
      fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
    apply Finite.of_surjective f
    rintro ⟨⟨k,u⟩,h⟩
    exact ⟨⟨⟨k,h.1⟩,⟨u,h.2⟩⟩,rfl⟩

theorem rank (K : Type*) [CommRing K] [IsDomain K] [StrongRankCondition K] {n : ℕ} {L : Square (Labels n)}
    (h : Sym L) : Module.finrank K (space K n L) = Nat.card (Index n L) :=
  Module.finrank_eq_nat_card_basis (basis K h)

end Shift

end GraphicCuts

end
end CommutingLifts
