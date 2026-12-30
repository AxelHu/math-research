module
public import CommutingLifts.CommutingLeavesTwoScales

/-!
# All-length support on a graph from the first two prime-power scales
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lengths

variable {p : ℕ}

variable {V : Type*} (G : SimpleGraph V) (j : ℕ)

/-- Extra size e above j+2 and unused length m. Existence of a connected
support of size ≤ m, with fewer than j marked vertices outside its closed
neighbourhood. -/
def fits (e m : ℕ) : Prop :=
  ∃ S E : Finset V, (G.induce (S : Set V)).Connected ∧ S.card ≤ m ∧
     E.card = j+2+e ∧
     (∀ a ∈ E, ∀ b ∈ E, ¬G.Adj a b) ∧
     (E.filter fun a => a ∉ S ∧ ∀ b ∈ S, ¬G.Adj a b).card < j

variable {G j} in
theorem fits.mono {e m e' m' : ℕ} (h : fits G j e m) (he : e' ≤ e) (hm : m ≤ m') :
    fits G j e' m' := by
  obtain ⟨S,E,hS,hs,hE,hi,hb⟩ := h
  obtain ⟨D,hd,hdc⟩ := exists_subset_card_eq (show j+2+e' ≤ E.card by omega)
  refine ⟨S,D,hS,hs.trans hm,hdc,fun a ha b hb => hi a (hd ha) b (hd hb),?_⟩
  exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ hd)) hb

def supported (p n : ℕ) : Prop :=
  ∃ k e m, occurs p k e ∧ fits G j e m ∧ n = j+2+e+p^k*m

def firstScale (p n : ℕ) : Prop :=
  ∃ u m, fits G j (D p*u) m ∧ n = j+2+D p*u+p*m

def secondScale (p n : ℕ) : Prop :=
  ∃ u m, fits G j (D p*u+B p) m ∧ n = j+2+(D p*u+B p)+p^2*m

lemma lift_two (u : ℕ) : occurs p 2 (D p*u+B p) := by
  refine ⟨D p*u,0,1,⟨u,rfl⟩,le_rfl,?_⟩
  simp [step, D, B]

theorem two_scales (hp : 1 < p) (n : ℕ) :
    supported G j p n ↔ firstScale G j p n ∨ secondScale G j p n := by
  constructor
  · rintro ⟨k,e,m,he,hm,rfl⟩
    match k with
    | 0 => exact (show False from he).elim
    | 1 =>
      obtain ⟨u,rfl⟩ := he
      exact .inl ⟨u,m,hm,by rw [pow_one]⟩
    | k+2 =>
      obtain ⟨u,b,r,hb,rfl⟩ := compressed hp k he
      have h1 : m ≤ r+p^k*m := le_trans
        (Nat.le_mul_of_pos_left m (Nat.pow_pos (show 0 < p by omega))) (Nat.le_add_left _ _)
      rcases Nat.eq_zero_or_pos b with h|h
      · subst b
        have h2 : m ≤ p*(r+p^k*m) :=
          h1.trans (Nat.le_mul_of_pos_left _ (by omega))
        refine .inl ⟨u,p*(r+p^k*m),hm.mono (by omega) h2,?_⟩
        rw [pow_add]
        ring
      · have hb' : b=1 := by omega
        subst b
        refine .inr ⟨u,r+p^k*m,hm.mono (by rw [mul_one]; omega) h1,?_⟩
        rw [pow_add]
        ring
  · rintro (⟨u,m,hm,rfl⟩|⟨u,m,hm,rfl⟩)
    · exact ⟨1,D p*u,m,⟨u,rfl⟩,hm,by rw [pow_one]⟩
    · exact ⟨2,D p*u+B p,m,lift_two u,hm,rfl⟩

end Lengths

end CommutingLeaves

end
end CommutingLifts
