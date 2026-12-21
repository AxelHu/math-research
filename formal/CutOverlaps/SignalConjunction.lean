import CutOverlaps.SignalSubadd

/-! Each proposal is checked at every site. The site that
distinguishes a false proposal may depend on both spellings. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal.Copies
open Cells Decision

variable {Ω M J : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M]
    {μ : Measure Ω} {X R : Cells Ω} (q : Copies μ X J)
    {O : J → Cells Ω} {F : Ω → M} {E : J → Set Ω} {β ε r : ℝ}

def Checks (O : J → Cells Ω) (R : Cells Ω) (F : Ω → M) (r β ε : ℝ) : Prop :=
  ∀ x, ∃ E : J → Set Ω,
    (∀ i, ∃ m : MeasurableSet (E i), (O i).refines (flag (E i) m) ∧
      β * μ.real (X.atPoint x) ≤ (q.site i).real (X.atPoint x ∩ E i)) ∧
    ∀ y ∈ R.atPoint x, r ≤ dist (F y) (F x) → ∃ i,
      (q.site i).real (X.atPoint y ∩ E i) ≤ ε * μ.real (X.atPoint y)

variable [Fintype J] [IsProbabilityMeasure μ]

omit [PseudoMetricSpace M] [IsProbabilityMeasure μ] in
theorem honest (x : Ω) (nn : 0 ≤ β)
    (h : ∀ i, β * μ.real (X.atPoint x) ≤ (q.site i).real (X.atPoint x ∩ E i)) :
    β^(Fintype.card J) * μ.real (X.atPoint x) ≤
      q.law.real (Prod.fst ⁻¹' X.atPoint x ∩ every E) := by
  rw [q.all_mass,mul_comm (β^_)]
  rcases (measureReal_nonneg (μ := μ) (s := X.atPoint x)).eq_or_lt with zero|pos
  · rw [←zero,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ pos.le
  rw [←Finset.card_univ,←Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => nn) ?_
  intro i _
  have hit := h i
  have mem : X.atPoint x ∈ X.parts := X.finite.mem_toFinset.mpr (mem_range_self x)
  rw [inter_comm,measureReal_def (μ := q.site i),←q.row_site _ mem,ENNReal.toReal_mul,
    mul_comm β] at hit
  exact le_of_mul_le_mul_left hit pos

omit [PseudoMetricSpace M] [IsProbabilityMeasure μ] in
theorem missed (y : Ω) (m : ∀ i, MeasurableSet (E i))
    (h : ∃ i, (q.site i).real (X.atPoint y ∩ E i) ≤ ε * μ.real (X.atPoint y)) :
    q.law.real (Prod.fst ⁻¹' X.atPoint y ∩ every E) ≤ ε * μ.real (X.atPoint y) := by
  obtain ⟨i,small⟩ := h
  have mem : X.atPoint y ∈ X.parts := X.finite.mem_toFinset.mpr (mem_range_self y)
  have sub : Prod.fst ⁻¹' X.atPoint y ∩ every E ⊆ X.atPoint y ×ˢ (Function.eval i ⁻¹' E i) :=
    fun z hz => ⟨hz.1,mem_every.mp hz.2 i⟩
  have le := measure_mono (μ := q.law) sub
  rw [q.one_row _ mem i (m i),inter_comm (E i) (X.atPoint y)] at le
  exact (ENNReal.toReal_mono (measure_ne_top _ _) le).trans small

theorem together (test : q.Checks O R F r β ε) (nn : 0 ≤ β) (P : Cells Ω) :
    Tests q.law (base J X) (q.allRead O P) (base J R) (F ∘ Prod.fst)
      r (β^(Fintype.card J)) ε := by
  intro z
  obtain ⟨E,all,miss⟩ := test z.1
  choose m read hit using all
  have flags : ∀ x y, y ∈ (q.allRead O P).atPoint x → (x ∈ every E ↔ y ∈ every E) := by
    intro x y hy
    rw [q.readings,mem_every] at hy
    rw [mem_every,mem_every]
    exact forall_congr' fun i => (flag_iff (m i)).mp (read i) _ _ (hy i)
  have stable : Stable (q.allRead O P) (every E) :=
    fun x hx y hy => (flags x y hy).mp hx
  refine ⟨every E,stable.measurable,(flag_iff _).mpr flags,?_,?_⟩
  · rw [q.base_mass]
    exact q.honest z.1 nn hit
  · intro y hy far
    rw [q.base_mass]
    exact q.missed y.1 m (miss y.1 hy far)

end CutOverlaps.Signal.Copies
