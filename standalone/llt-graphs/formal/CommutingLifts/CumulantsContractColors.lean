module
public import CommutingLifts.CumulantsForestOrder

/-!
# The terminal coloring is contraction by connected components and the remaining rank is the nullity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

namespace Plan

variable (P : g.Plan s n) {t m : ℕ} {Z : g.Plan t m}

/-- A partition containing every edge of the color multigraph. -/
def connected_blocks (π : Part s) : Prop :=
  ∀ i, π (P.c (P.pair i).val.1) (P.c (P.pair i).val.2)

@[instance_reducible] def components := sInf {π : Part s | P.connected_blocks π}

omit [Fintype T] in
theorem connected_components : P.connected_blocks P.components := by
  intro i
  change ∀ π ∈ {π : Part s | P.connected_blocks π},
    π (P.c (P.pair i).val.1) (P.c (P.pair i).val.2)
  exact fun _ h => h i

def cycleRank := n + Restrictions.blocks P.components - (s+1)

omit [Fintype T] in
theorem contract (h : P.Contracts Z) :
    ∃ q : Clr s → Clr t, Function.Surjective q ∧ q none = none ∧ Z.c = q ∘ P.c ∧
      Z.b (final m) = P.b (final n) ∧
      P.connected_blocks (Setoid.ker q) ∧
      ∀ π, P.connected_blocks π → Setoid.ker q ≤ π := by
  induction h with
  | stop h =>
    exact ⟨id,Function.surjective_id,rfl,rfl,rfl,fun i => h i,fun π _ x y he =>
      by change x = y at he; rw [he]⟩
  | @step s n t m Q Z H _ ih =>
    obtain ⟨q,ho,h₀,hc,hb,hn,hmin⟩ := ih
    refine ⟨q ∘ H.q,ho.comp (fun x => ⟨_,H.section_q x⟩),?_,hc,hb,?_,?_⟩
    · rw [Function.comp_apply,H.q_zero,h₀]
    · intro i
      cases i using Fin.cases with
      | zero => exact congrArg q H.eq
      | succ j => exact hn j
    · intro π hπ
      obtain ⟨η,rfl⟩ := H.covers π (hπ 0)
      have he : (Q.shrink H).connected_blocks η := fun j => hπ j.succ
      exact fun _ _ hx => hmin η he hx

omit [Fintype T] in
theorem graph (h : P.Contracts Z) :
    ∃ q : Clr s → Clr t, Function.Surjective q ∧ q none = none ∧ Z.c = q ∘ P.c ∧
      Z.b (final m) = P.b (final n) ∧ Setoid.ker q = P.components ∧
      Restrictions.blocks P.components = t+1 ∧ m = P.cycleRank := by
  obtain ⟨q,hs,h0,hc,hb,he,hmin⟩ := P.contract h
  have hq : Setoid.ker q = P.components :=
    le_antisymm (hmin _ P.connected_components) (sInf_le (show Setoid.ker q ∈
      {π : Part s | P.connected_blocks π} from he))
  have ht : Restrictions.blocks P.components = t+1 := by
    rw [← hq,Restrictions.blocks]
    simpa only [Clr,Fintype.card_option,Fintype.card_fin] using
      Fintype.card_congr (Setoid.quotientKerEquivOfSurjective _ hs)
  refine ⟨q,hs,h0,hc,hb,hq,ht,?_⟩
  have ha := (P.accounting h).2.2.1
  rw [cycleRank,ht]
  omega

end Plan
end Grid

end Cumulants

end
end CommutingLifts
