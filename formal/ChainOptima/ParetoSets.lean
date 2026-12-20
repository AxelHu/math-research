import ChainOptima.Pareto
import ChainOptima.IsolatedChain

/-! The Pareto frontier has finitely many positive realizations.
For a fixed vector of costs the sum of all the coordinates is fixed,
so isolation in the corresponding scalar sublevel suffices. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {w z : α → ℝ} {n : ℕ}

theorem FiniteUpper.add (hw : FiniteUpper w) (hz : FiniteUpper z) :
    FiniteUpper (fun x => w x + z x) := by
  intro b hb
  refine ((hw _ (half_pos hb)).union (hz _ (half_pos hb))).subset ?_
  intro x hx
  change b ≤ w x + z x at hx
  by_cases h : b/2 ≤ w x
  · exact Or.inl h
  exact Or.inr (show b/2 ≤ z x by linarith only [h,hx])

theorem finite_upper_sum {W : ι → α → ℝ} (hW : ∀ i, FiniteUpper (W i))
    (F : Finset ι) : FiniteUpper (fun x => ∑ i ∈ F, W i x) := by
  induction F using Finset.induction_on with
  | empty =>
    intro b hb
    simp [not_le.mpr hb]
  | @insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hW i).add ih

theorem FiniteUpper.fiber (hw : FiniteUpper w) (h0 : ∀ x, 0 ≤ w x) (n : ℕ) (a : ℝ) :
    {T : Finset α | T.card ≤ n ∧ (∀ x ∈ T, 0 < w x) ∧ (∑ x ∈ T, w x) = a}.Finite := by
  let B := {T : Finset α | T.card ≤ n ∧ (∀ x ∈ T, 0 < w x) ∧ (∑ x ∈ T, w x) = a}
  rcases Set.eq_empty_or_nonempty B with h|⟨S,hS⟩
  · change B.Finite
    rw [h]
    exact Set.finite_empty
  let P := {T : Finset α | T.card ≤ n ∧ (∀ x ∈ T, 0 < w x) ∧ (∑ x ∈ T, w x) ≤ a}
  have ha : 0 ≤ a := hS.2.2 ▸ Finset.sum_nonneg (fun x _ => h0 x)
  have had : Admissible P w n := by
    refine ⟨by simp [P,ha],?_,fun _ hT => hT.1,fun _ hT => hT.2.1⟩
    intro T U hT hU
    exact ⟨(Finset.card_le_card hU).trans hT.1,fun x hx => hT.2.1 x (hU hx),
      (Finset.sum_le_sum_of_subset_of_nonneg hU (fun x _ _ => h0 x)).trans hT.2.2⟩
  obtain ⟨V,hV,F,e,he,h⟩ := had.isolated hw
  refine F.powerset.finite_toSet.subset ?_
  rintro T ⟨ht,hp,hh⟩
  refine Finset.mem_powerset.mpr (h T ⟨ht,hp,hh.le⟩ ?_).2
  rw [hh]
  exact hV.2.2.trans_lt (lt_add_of_pos_right _ he)

def Active (W : ι → α → ℝ) (T : Finset α) : Prop :=
  ∀ x ∈ T, ∃ i, 0 < W i x

def ParetoSets (W : ι → α → ℝ) (P : Set (Finset α)) : Set (Finset α) :=
  {T ∈ P | Active W T ∧ costs W T ∈ frontier W P}

variable [Finite ι] {W : ι → α → ℝ} {P : Set (Finset α)}

theorem pareto_sets_finite (hW : ∀ i, FiniteUpper (W i)) (h0 : ∀ i x, 0 ≤ W i x)
    (hn : ∀ T ∈ P, T.card ≤ n) : (ParetoSets W P).Finite := by
  letI := Fintype.ofFinite ι
  have hf := finite_upper_sum hW Finset.univ
  have hp (x : α) : 0 ≤ ∑ i, W i x := Finset.sum_nonneg fun i _ => h0 i x
  have he := (frontier_finite hW h0 hn).biUnion (fun v _ => hf.fiber hp n (∑ i, -v i))
  refine he.subset ?_
  rintro T ⟨hT,ha,hv⟩
  refine Set.mem_iUnion₂.mpr ⟨costs W T,hv,hn T hT,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := ha x hx
    exact Finset.sum_pos' (fun j _ => h0 j x) ⟨i,Finset.mem_univ i,hi⟩
  simp only [costs,neg_neg]
  exact Finset.sum_comm

end ChainOptima
