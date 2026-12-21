import CutOverlaps.DecisionAtoms
import CutOverlaps.Forest

/-! It suffices to give one informative cut for any unresolved
union of input atoms. A finite tree is constructed by induction,
with no depth, shape, or prescribed order of decisions. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Decision

variable {Ω : Type*} [MeasurableSpace Ω] {P V O : Cells Ω}
    {D R C A : Set Ω} {μ : Measure Ω} {β δ : ℝ}

def touched (P : Cells Ω) (D : Set Ω) :=
  P.parts.filter (fun U => (U ∩ D).Nonempty)

theorem Stable.shrink (stable : Stable P C) (sub : C ⊆ D) {x : Ω}
    (hx : x ∈ D) (out : x ∉ C) : (touched P C).card < (touched P D).card := by
  apply Finset.card_lt_card
  constructor
  · intro W hW
    obtain ⟨h,⟨y,hy⟩⟩ := Finset.mem_filter.mp hW
    exact Finset.mem_filter.mpr ⟨h,y,hy.1,sub hy.2⟩
  intro inc
  have live : P.atPoint x ∈ touched P D := Finset.mem_filter.mpr
    ⟨P.finite.mem_toFinset.mpr (mem_range_self x),x,P.mem x,hx⟩
  obtain ⟨y,hy⟩ := (Finset.mem_filter.mp (inc live)).2
  exact out (stable y hy.2 (by rw [P.stable hy.1]; exact P.mem _))

def Cuts (μ : Measure Ω) (P V O : Cells Ω) (β δ : ℝ) (R : Set Ω) : Prop :=
  ∀ D ⊆ R, MeasurableSet D → Stable P D → ¬ Solved μ V D →
    ∃ A, ∃ mA : MeasurableSet A, P.refines (Cells.flag A mA) ∧
      Nonempty (Test μ O β δ D A)

theorem nonempty_of_positive {U : Set Ω} (h : 0 < μ.real U) : U.Nonempty := by
  rcases U.eq_empty_or_nonempty with e|g
  · rw [e,measureReal_empty] at h
    exact (lt_irrefl _ h).elim
  exact g

theorem Cuts.build [IsFiniteMeasure μ] (c : Cuts μ P V O β δ R)
    (mR : MeasurableSet R) (sR : Stable P R) : Tree μ P V O β δ R := by
  suffices step : ∀ n : ℕ, ∀ D ⊆ R, MeasurableSet D → Stable P D →
      (touched P D).card = n → Tree μ P V O β δ D from step _ R Subset.rfl mR sR rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D sub mD st hn
    by_cases h : Solved μ V D
    · exact Tree.leaf h
    obtain ⟨A,mA,known,⟨t⟩⟩ := c D sub mD st h
    obtain ⟨x,hx⟩ := nonempty_of_positive t.pos
    have right : 0 < μ.real (D ∩ Aᶜ) := by
      linarith only [t.pos,t.small,Cells.cut_mass μ mD mA]
    obtain ⟨y,hy⟩ := nonempty_of_positive right
    have ls := st.left known
    have rs := st.right known
    have l := ls.shrink inter_subset_left hy.1 (fun z => hy.2 z.2)
    have r := rs.shrink inter_subset_left hx.1 (fun z => z.2 hx.2)
    rw [hn] at l r
    exact Tree.fork mA known t
      (ih _ l _ (inter_subset_left.trans sub) (mD.inter mA) ls rfl)
      (ih _ r _ (inter_subset_left.trans sub) (mD.inter mA.compl) rs rfl)

end CutOverlaps.Decision
