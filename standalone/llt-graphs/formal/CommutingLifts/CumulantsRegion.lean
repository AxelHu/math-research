module
public import CommutingLifts.CumulantsBlockPairs
public import CommutingLifts.CumulantsLLTSchur

/-!
# Independent semistandard subtuples in the original attack order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Finset Equiv Stock Blocks Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ}

abbrev Region (p : T → Prop) := {x : V // p (g.tag x)}

def legal {p : T → Prop} (u : g.Region p → L) :=
  (∀ i j, g.Vert i.val j.val → u j < u i) ∧ (∀ i j, g.Horiz i.val j.val → u i ≤ u j)

def onRegion (p : T → Prop) (u : V → L) (x : g.Region p) := u x.val

omit [Fintype V] [Fintype C] [Fintype T] in
theorem split_valid {J : Type*} (b : T → J) (u : V → L) :
    g.Valid u ↔ ∀ j, g.legal (g.onRegion (fun t => b t = j) u) := by
  constructor
  · intro h _
    exact ⟨fun i j => h.vert i.val j.val,fun i j => h.horiz i.val j.val⟩
  · intro h
    constructor
    · intro x y e
      have ht : b (g.tag y) = b (g.tag x) := congrArg (b ∘ g.diag) e.1.symm
      exact (h _).1 ⟨x,rfl⟩ ⟨y,ht⟩ e
    · intro x y e
      exact (h _).2 ⟨x,rfl⟩ ⟨y,congrArg b e.1.symm⟩ e

def localInv {p : T → Prop} (w : g.Region p → L) (z : Pairs (Subtype p)) :=
  Fintype.card {a : g.Region p × g.Region p //
    g.original (Blocks.forget z) a.1.val a.2.val ∧ w a.2 < w a.1}

omit [Fintype C] [Fintype T] in
theorem localInv_eq {p : T → Prop} (u : V → L) (z : Pairs (Subtype p)) :
    g.localInv (g.onRegion p u) z = g.attacks u (Blocks.forget z) := by
  rw [attacks,← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Classical.choice
  refine restrict_count (fun x : g.Region p => x.val) Subtype.val_injective
    (fun x y => g.original (Blocks.forget z) x.val y.val ∧ u y.val < u x.val)
    (fun x y => g.original (Blocks.forget z) x y ∧ u y < u x)
    (fun _ _ => Iff.rfl) ?_
  rintro x y ⟨hxy,_⟩
  have he : p (Blocks.forget z).val.1 := z.val.1.property
  have hf : p (Blocks.forget z).val.2 := z.val.2.property
  rcases hxy with ⟨hx,hy,_⟩|⟨hy,hx,_⟩
  · exact ⟨⟨⟨x,hx ▸ he⟩,rfl⟩,⟨⟨y,hy ▸ hf⟩,rfl⟩⟩
  · exact ⟨⟨⟨x,hx ▸ hf⟩,rfl⟩,⟨⟨y,hy ▸ he⟩,rfl⟩⟩

end Grid

end Cumulants

end
end CommutingLifts
