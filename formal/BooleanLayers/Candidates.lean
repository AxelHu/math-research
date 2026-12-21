import BooleanLayers.Interpolation

/-! The finite candidate list contains every optimum. This argument
constructs a strictly better list element for each point off the list. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {P : ℝ}

def candidates : Finset ℝ :=
  univ.image T.ending ∪ ((univ.image fun i => 1/T.w i).filter fun x => x ≤ 1)

def IsBest (P : ℝ) : Prop :=
  0 < P ∧ P ≤ 1 ∧ ∀ V, 0 < V → V ≤ 1 → T.risk P ≤ T.risk V

theorem candidate_iff : P ∈ T.candidates ↔
    (∃ i, T.ending i = P) ∨ ((∃ i, 1/T.w i = P) ∧ P ≤ 1) := by
  simp [candidates]

theorem candidate_ending (i : ι) : T.ending i ∈ T.candidates :=
  T.candidate_iff.mpr (Or.inl ⟨i,rfl⟩)

theorem candidate_before (i : ι) : T.before i ∈ insert 0 T.candidates := by
  rcases T.before_cases i with h|⟨j,_,h⟩
  · rw [h]
    exact mem_insert_self _ _
  · rw [← h]
    exact mem_insert_of_mem (T.candidate_ending j)

theorem candidate_bounds (hp : P ∈ T.candidates) : 0 < P ∧ P ≤ 1 := by
  rcases T.candidate_iff.mp hp with ⟨i,rfl⟩|⟨⟨i,rfl⟩,h⟩
  · exact ⟨T.ending_pos i,T.ending_le i⟩
  · exact ⟨one_div_pos.mpr (T.positive i),h⟩

theorem list_improvement (hp : 0 < P) (hu : P ≤ 1) (hoff : P ∉ T.candidates) :
    ∃ V ∈ T.candidates, T.risk V < T.risk P := by
  obtain ⟨i,h₁,h₂⟩ := T.straddling hp hu
  let left := (insert 0 T.candidates).filter (fun x => x ≤ P)
  let right := T.candidates.filter (fun x => P ≤ x)
  have hl : T.before i ∈ left := mem_filter.mpr ⟨T.candidate_before i,h₁.le⟩
  have hr : T.ending i ∈ right := mem_filter.mpr ⟨T.candidate_ending i,h₂⟩
  have hln : left.Nonempty := ⟨_,hl⟩
  have hrn : right.Nonempty := ⟨_,hr⟩
  let A := left.max' hln
  let B := right.min' hrn
  have hA : A ∈ left := max'_mem _ _
  have hB : B ∈ right := min'_mem _ _
  have hA₀ := (mem_filter.mp hA).1
  have hB₀ := (mem_filter.mp hB).1
  have hP : P ∉ insert 0 T.candidates := by simp [hp.ne',hoff]
  have ha : A < P := lt_of_le_of_ne (mem_filter.mp hA).2 (by
    intro h
    exact hP (h ▸ hA₀))
  have hb : P < B := lt_of_le_of_ne (mem_filter.mp hB).2 (by
    intro h
    exact hoff (h.symm ▸ hB₀))
  have hcut (j : ι) : 1/T.w j ≤ A ∨ B ≤ 1/T.w j := by
    rcases le_or_gt (1/T.w j) 1 with h|h
    · have he := T.candidate_iff.mpr (Or.inr ⟨⟨j,rfl⟩,h⟩)
      rcases le_total (1/T.w j) P with h'|h'
      · left
        exact le_max' left _ (mem_filter.mpr ⟨mem_insert_of_mem he,h'⟩)
      · right
        exact min'_le right _ (mem_filter.mpr ⟨he,h'⟩)
    · exact Or.inr ((T.candidate_bounds hB₀).2.trans h.le)
  have h₃ : T.before i ≤ A := le_max' left _ hl
  have h₄ : B ≤ T.ending i := min'_le right _ hr
  rcases T.better_endpoint h₃ h₄ ha hb hcut with ⟨h₅,h₆⟩|h₆
  · exact ⟨A,(mem_insert.mp hA₀).resolve_left h₅.ne',h₆⟩
  · exact ⟨B,hB₀,h₆⟩

theorem best_on_list (h : T.IsBest P) : P ∈ T.candidates := by
  by_contra hoff
  obtain ⟨V,hv,hlt⟩ := T.list_improvement h.1 h.2.1 hoff
  have hb := T.candidate_bounds hv
  exact hlt.not_ge (h.2.2 V hb.1 hb.2)

theorem best_iff : T.IsBest P ↔ P ∈ T.candidates ∧
    ∀ V ∈ T.candidates, T.risk P ≤ T.risk V := by
  constructor
  · intro h
    refine ⟨T.best_on_list h,?_⟩
    intro V hv
    exact h.2.2 V (T.candidate_bounds hv).1 (T.candidate_bounds hv).2
  · rintro ⟨hp,h⟩
    have hb := T.candidate_bounds hp
    refine ⟨hb.1,hb.2,?_⟩
    intro V hv hu
    by_cases he : V ∈ T.candidates
    · exact h V he
    · obtain ⟨W,hw,hlt⟩ := T.list_improvement hv hu he
      exact (h W hw).trans hlt.le

theorem best_exists : ∃ P, T.IsBest P := by
  obtain ⟨a,_,_⟩ := T.varying
  obtain ⟨P,hp,hmin⟩ := exists_min_image T.candidates T.risk ⟨_,T.candidate_ending a⟩
  exact ⟨P,T.best_iff.mpr ⟨hp,hmin⟩⟩

end BooleanLayers.Table
