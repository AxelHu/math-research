module
public import CommutingLifts.CumulantsGraphCuts

/-!
# Connectivity, edge counts and Möbius cancellation, including loops
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Multigraph
open Restrictions ChainWeight Finset Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType

variable {E : Type*} {s : ℕ} (x y : E → Clr s) (J : Finset E)

def Inside (π : Part s) := ∀ e ∈ J, π (x e) (y e)

@[instance_reducible] def components := sInf {π | Inside x y J π}

def Connected := components x y J = ⊤

theorem components_le (π : Part s) : components x y J ≤ π ↔ Inside x y J π :=
  ⟨fun h e he => h (show components x y J (x e) (y e) from fun _ hh => hh e he),
    fun h => sInf_le (show π ∈ {q | Inside x y J q} from h)⟩

theorem add_edge (π : Part s) (a b : Clr s) :
    ∃ η : Part s, π ≤ η ∧ η a b ∧ blocks π ≤ blocks η + 1 := by
  let move (t : Quotient π) := if t = key π a then key π b else t
  let f := move ∘ key π
  let η := Setoid.ker f
  refine ⟨η,fun _ _ h => congrArg move (key_eq.mpr h),?_,?_⟩
  · change move (key π a) = move (key π b)
    simp [move]
  · let g : {t : Quotient π // t ≠ key π a} → Set.range f :=
      fun t => ⟨t.val,by
        obtain ⟨u,hu⟩ := Quotient.mk_surjective t.val
        change key π u = _ at hu
        refine ⟨u,?_⟩
        change move (key π u) = _
        rw [hu]
        exact ite_eq_right t.property⟩
    have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun z : Set.range f => z.val) h)
    have h := Fintype.card_le_of_injective g hg
    rw [Fintype.card_subtype_compl (fun z => z = key π a),Fintype.card_subtype_eq] at h
    rw [blocks,blocks,Fintype.card_congr (Setoid.quotientKerEquivRange f)]
    omega

theorem count_blocks : ∃ π : Part s, Inside x y J π ∧ s+1 ≤ blocks π + J.card := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Setoid.ker id,fun _ he => (notMem_empty _ he).elim,?_⟩
    rw [blocks,Fintype.card_congr (Setoid.quotientKerEquivOfSurjective _ Function.surjective_id)]
    simp [Clr]
  | @insert e J he ih =>
    obtain ⟨π,hπ,hb⟩ := ih
    obtain ⟨η,h₁,h₂,h₃⟩ := add_edge π (x e) (y e)
    refine ⟨η,?_,by rw [card_insert_of_notMem he]; omega⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact h₂
    · exact h₁ (hπ _ ht)

theorem edge_lower (hc : Connected x y J) : s ≤ J.card := by
  obtain ⟨π,hπ,h⟩ := count_blocks x y J
  have he := (components_le x y J π).mpr hπ
  rw [show components x y J = ⊤ from hc] at he
  rw [top_le_iff.mp he,one_block] at h
  omega

theorem signed_sum :
    (∑ π : Part s with Inside x y J π, Series.mu π) =
      if Connected x y J then 1 else 0 := by
  have hw (π : Part s) : Series.mu π = weight π := (factorial π).symm
  simp_rw [hw,← components_le]
  by_cases h : components x y J = ⊤
  · simp [Connected,h,Finset.sum_filter,weight_top]
  · rw [sum_above _ h,ite_eq_right (show ¬ Connected x y J from h)]

end Multigraph

end Cumulants

end
end CommutingLifts
