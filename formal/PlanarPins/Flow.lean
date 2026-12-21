import PlanarPins.Equality

/-! Conditional mutual information for finite observations and a rounded reference test. -/

noncomputable section
open Set Filter SharpProfiles SpreadProjections PinnedProfiles PairedEntropy IrregularPins Real
open scoped Classical

namespace PlanarPins


variable {Ω A B I J : Type*} [Fintype Ω] (Q P : Law Ω)

def flow (F : Ω → A) (D : Ω → I) (Y : Ω → B) :=
  givenH Q F D - givenH Q (bundle F Y) D

theorem exchange (F : Ω → A) (D : Ω → I) (Y : Ω → B) :
    flow Q F D Y = flow Q F Y D := by
  unfold flow
  linarith only [swap_cost Q F D Y]

theorem flow_chain (F : Ω → A) (D : Ω → I) (C : Ω → J) (Y : Ω → B) :
    flow Q F (bundle D C) Y = flow Q F D Y + flow Q (bundle F D) C Y := by
  rw [exchange,exchange Q F D Y,exchange Q (bundle F D) C Y]
  have he : givenH Q (bundle F (bundle D C)) Y = givenH Q (bundle (bundle F D) C) Y := by
    rw [givenH_info,givenH_info]
    apply Q.ev_congr
    intro x _
    simp only [info,Law.fibre,bundle,Prod.mk.injEq,and_assoc]
  unfold flow
  rw [he]
  ring

theorem flow_le (F : Ω → A) (D : Ω → I) (Y : Ω → B) :
    flow Q F D Y ≤ givenH Q F D :=
  sub_le_self _ (givenH_ge _ _ _)

variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]

theorem flow_mono (F : Ω → A) {D : Ω → I} {C : Ω → J}
    (h : Refines D C) (Y : Ω → B) : flow Q F D Y ≤ flow Q F C Y := by
  rw [exchange,exchange Q F C Y]
  exact sub_le_sub le_rfl (conditioning Q (bundle_ref (self_ref F) h) Y)

theorem flow_gate (F : Ω → A) (D : Ω → I) (C : Ω → J) (Y : Ω → B) :
    flow Q F D Y ≤ givenH Q F C + flow Q (bundle F C) D Y := by
  have hh := flow_mono Q F (second_ref C D) Y
  rw [flow_chain] at hh
  exact hh.trans (add_le_add (flow_le Q _ _ _) le_rfl)

theorem coarse (F : Ω → A) (D : Ω → I) (C : Ω → J) (Y : Ω → B) :
    givenH Q F C ≤ flow Q F D Y + givenH Q (bundle F D) C + givenH Q (bundle F Y) C := by
  have hh := flow_mono Q F (second_ref D C) Y
  rw [flow_chain] at hh
  exact (sub_le_iff_le_add.mp (hh.trans (add_le_add le_rfl (flow_le Q _ _ _))))

theorem cross (h : Q.Dominated P) (F : Ω → A) (D : Ω → I) :
    givenH Q F D ≤ Q.ev (info P F D) ∧ Q.ev (info P F D) ≤ givenH Q F D + Q.kl P := by
  have he : Q.ev (info P F D) = Q.ev (info P F (bundle F D)) := by
    apply Q.ev_congr
    intro x hx
    rw [info,info,conditional_atom P F D (h _ hx)]
  rw [he,conditional_cross Q P h (first_ref F D),givenH]
  have hh := Q.chain_rule P h (first_ref F D)
  have hn : 0 ≤ Q.ev (Q.localCost P F (bundle F D)) := by
    rw [←Q.ev_const 0]
    exact Q.ev_mono fun x hx => Law.kl_nonneg _ _ (Law.read_dom _ _ (Q.fibre_dom P h F hx) _)
  exact ⟨le_add_of_nonneg_right (hh ▸ hn),add_le_add le_rfl
    ((sub_le_self _ (Q.cost_nonneg P h F)).trans (Q.cost_le P h _))⟩

/-- Independence is imposed only for the rounded reference P. -/
theorem conditional_bound (h : Q.Dominated P) (F : Ω → A) (D : Ω → I) (Y : Ω → B)
    (hi : ∀ x, 0 < P.w x →
      (P.fibre F (F x)).massAt D x = (P.fibre (bundle F Y) (bundle F Y x)).massAt D x) :
    flow Q F D Y ≤ Q.kl P := by
  have he : Q.ev (info P F D) = Q.ev (info P (bundle F Y) D) := by
    apply Q.ev_congr
    intro x hx
    rw [info,info,hi x (h _ hx)]
  exact sub_le_iff_le_add'.mpr ((cross Q P h F D).1.trans
    (he.le.trans (cross Q P h (bundle F Y) D).2))

end PlanarPins
