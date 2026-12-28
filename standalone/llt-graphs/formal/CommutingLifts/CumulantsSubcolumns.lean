module
public import CommutingLifts.CumulantsBlockPairs
public import CommutingLifts.CumulantsMacdonald

/-!
# The HHL statistic on a genuine sublist of columns
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Blocks Alternant Polynomial
variable [LinearOrder T] {p : T → Prop} {n s : ℕ}

def lengths (h : T → ℕ) (p : T → Prop) (t : Subtype p) := h t.val

def includeBox (v : Box (lengths h p)) : Box h := ⟨v.1.val,v.2⟩

omit [LinearOrder T] in
theorem include_injective : Function.Injective (includeBox (h := h) (p := p)) := by
  rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ e
  have h' : a = b := congrArg Sigma.fst e
  subst b
  change (⟨a,i⟩ : Box h) = ⟨a,j⟩ at e
  have h'' := Sigma.mk.inj_iff.mp e
  have hi : i = j := eq_of_heq h''.2
  rw [hi]

omit [LinearOrder T] in
theorem include_range {v : Box h} (h' : p v.1) : v ∈ Set.range (includeBox (p := p)) :=
  ⟨⟨⟨v.1,h'⟩,v.2⟩,rfl⟩

theorem sub_attack (z : Pairs (Subtype p)) (x y : Box (lengths h p)) :
    attack z x y ↔ attack (forget z) (includeBox x) (includeBox y) := by
  simp only [attack,includeBox,forget,Subtype.ext_iff]

theorem sub_arm (w : Box h → L) (z : Pairs (Subtype p)) :
    (desc (w ∘ includeBox (p := p))).arm z = (desc w).arm (forget z) := by
  apply Fintype.card_congr
  exact { toFun := fun x => ⟨x.val,x.property⟩
          invFun := fun x => ⟨x.val,x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

variable [Fintype T]

theorem sub_inv (w : Box h → L) (z : Pairs (Subtype p)) :
    Fintype.card (Invs (w ∘ includeBox (p := p)) z) =
      Fintype.card (Invs w (forget z)) := by
  apply Fintype.card_congr
  apply Classical.choice
  refine restrict_count includeBox include_injective
    (fun x y => attack z x y ∧ w (includeBox y) < w (includeBox x))
    (fun x y => attack (forget z) x y ∧ w y < w x)
    (fun x y => and_congr_left' (sub_attack z x y)) ?_
  rintro x y ⟨hxy,_⟩
  have he : p (forget z).val.1 := z.val.1.property
  have hf : p (forget z).val.2 := z.val.2.property
  rcases hxy with ⟨hx,hy,_⟩|⟨hy,hx,_⟩
  · exact ⟨include_range (hx ▸ he),include_range (hy ▸ hf)⟩
  · exact ⟨include_range (hx ▸ hf),include_range (hy ▸ he)⟩

/-- Ordinary HHL inversion statistic of a single list of columns. -/
def inv (w : Box h → L) :=
  ∑ z : Pairs T, (Fintype.card (Invs w z) - (desc w).arm z)

theorem sub_inv_sum (w : Box h → L) (p : T → Prop) :
    inv (w ∘ includeBox (p := p)) =
      ∑ z : Pairs (Subtype p), (Fintype.card (Invs w (forget z)) - (desc w).arm (forget z)) := by
  unfold inv
  exact sum_congr rfl fun z _ => congrArg₂ Nat.sub (sub_inv w z) (sub_arm w z)

end Ribbon

end Cumulants

end
end CommutingLifts
