module
public import CommutingLifts.CollisionsSegments

/-!
# Separating two actual rows and reading the semistandard conditions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical
universe u

namespace Rows
open Split Bridge

attribute [local instance high] regionEq

variable {V T : Type u} {C : Type*} [LinearOrder V] [LinearOrder T] [LinearOrder C]
    [Fintype V] [Fintype T] [Fintype C] {g : Grid V C T} {i : T} {s m n a b j : ℕ}

variable (H : Horizontal g) (d : Edge T)


omit [Fintype T] in
theorem minimum (H : Horizontal g) : g.minimum d = 0 := by
  have ht : g.level = fun _ => 0 := funext fun v => (H _).level_zero v rfl
  have hf : g.Valid (fun _ : V => (0 : ℕ)) := ht ▸ g.canonical
  apply Nat.eq_zero_of_le_zero
  apply (g.true_minimum d).2
  exact ⟨_,hf,by simp [Grid.attacks]⟩

omit [Fintype T] in
theorem shift (H : Horizontal g) (D : g.Setting s) : D.b d = 0 :=
  Nat.eq_zero_of_le_zero ((D.ok d).trans_eq (minimum d H))

namespace Pair

omit [Fintype V] [Fintype C] [Fintype T]

abbrev L := H d.val.1
abbrev R := H d.val.2
abbrev Cell (g : Grid V C T) (d : Edge T) := g.Region (pair d)

def left (u : Fin (L H d).len) : Cell g d :=
  ⟨(L H d).box u,Or.inl ((L H d).tag u)⟩

def right (v : Fin (R H d).len) : Cell g d :=
  ⟨(R H d).box v,Or.inr ((R H d).tag v)⟩

theorem left_tag (u : Fin (L H d).len) :
    g.tag (left H d u).val = d.val.1 := (L H d).tag u

theorem right_tag (v : Fin (R H d).len) :
    g.tag (right H d v).val = d.val.2 := (R H d).tag v

theorem covers (z : Cell g d) : (∃ u, left H d u = z) ∨ (∃ v, right H d v = z) := by
  rcases z.property with h|h
  · obtain ⟨u,hu⟩ := (L H d).covered _ h
    exact Or.inl ⟨u,Subtype.ext hu⟩
  obtain ⟨v,hv⟩ := (R H d).covered _ h
  exact Or.inr ⟨v,Subtype.ext hv⟩

def split : (Fin (L H d).len ⊕ Fin (R H d).len) ≃ Cell g d :=
  Equiv.ofBijective (Sum.elim (left H d) (right H d)) (by
    constructor
    · rintro (u|u) (v|v) h
      · exact congrArg Sum.inl ((L H d).pos.injective (Subtype.ext (congrArg (fun x : Cell g d => x.val) h)))
      · exact (d.property.ne (((L H d).tag u).symm.trans
          ((congrArg (fun x : Cell g d => g.tag x.val) h).trans ((R H d).tag v)))).elim
      · exact (d.property.ne (((L H d).tag v).symm.trans
          ((congrArg (fun x : Cell g d => g.tag x.val) h.symm).trans ((R H d).tag u)))).elim
      exact congrArg Sum.inr ((R H d).pos.injective (Subtype.ext (congrArg (fun x : Cell g d => x.val) h)))
    · intro z
      rcases covers H d z with ⟨u,rfl⟩|⟨v,rfl⟩
      · exact ⟨Sum.inl u,rfl⟩
      exact ⟨Sum.inr v,rfl⟩)

theorem decompose {M : Type*} [AddCommMonoid M] [Fintype (Cell g d)] (f : Cell g d → M) :
    ∑ v, f v = (∑ i, f (left H d i)) + ∑ j, f (right H d j) := by
  rw [← Equiv.sum_comp (split H d) f,Fintype.sum_sum_type]
  rfl

theorem legal (w : Cell g d → Fin m) : g.legal w ↔
    Monotone (w ∘ left H d) ∧ Monotone (w ∘ right H d) := by
  constructor
  · intro h
    exact ⟨Rect.rows_adjacent _ (fun i j hij => h.2 _ _ (((L H d).adjacent i j).mpr hij)),
      Rect.rows_adjacent _ (fun i j hij => h.2 _ _ (((R H d).adjacent i j).mpr hij))⟩
  rintro ⟨h₁,h₂⟩
  constructor
  · intro u v hv
    let P := H (g.tag u.val)
    have ht : g.tag v.val = g.tag u.val := congrArg g.diag hv.1.symm
    have he := hv.2
    rw [P.same_height _ rfl,P.same_height _ ht] at he
    omega
  intro u v hv
  have hh := hv.1
  rcases covers H d u with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases covers H d v with ⟨j,rfl⟩|⟨j,rfl⟩
  · have := ((L H d).adjacent i j).mp hv
    exact h₁ (show i ≤ j by omega)
  · rw [left_tag,right_tag] at hh
    exact (d.property.ne hh).elim
  · rw [right_tag,left_tag] at hh
    exact (d.property.ne hh.symm).elim
  have := ((R H d).adjacent i j).mp hv
  exact h₂ (show i ≤ j by omega)

end Pair
end Rows

end Collisions

end
end CommutingLifts
