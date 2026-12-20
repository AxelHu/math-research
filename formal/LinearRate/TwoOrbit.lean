import LinearRate.TwoReverse

/-! At any positive time equality in either sharp inequality can
be decided from the initial law. The only exceptional stratum has
full internal mass at time zero. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

def extremal : Prop := prob μ = 0 ∨ twins D μ

def eventualEquality : Prop :=
  (internal D μ = 1 ∧ (thinAtoms μ ∨ atomicPair μ D)) ∨
    (internal D μ < 1 ∧ extremal μ D)

theorem zero_forward (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hz : prob μ = 0) : prob (op.uncross μ) = 0 := by
  apply le_antisymm _ (prob_nonneg _)
  exact (sharp_step μ D op hd h).trans (by rw [hz, zero_mul])

theorem zero_open (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hr : internal D μ < 1) : prob (op.uncross μ) = 0 ↔ prob μ = 0 := by
  refine ⟨fun hz => ?_, zero_forward μ D op hd h⟩
  have hl := prob_floor μ D op hd h
  rw [hz] at hl
  exact le_antisymm (nonpos_of_mul_nonpos_left hl
    (pow_pos (sub_pos.mpr hr) 2)) (prob_nonneg μ)

theorem extremal_forward (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (he : extremal μ D) : extremal (op.uncross μ) D := by
  rcases he with hz | ht
  · exact Or.inl (zero_forward μ D op hd h hz)
  exact Or.inr (twins_step μ D op hd h ht).1

theorem extremal_open (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hr : internal D μ < 1) : extremal (op.uncross μ) D ↔ extremal μ D := by
  refine ⟨fun he => ?_, extremal_forward μ D op hd h⟩
  rcases he with hz | ⟨x,y,hc,hx,hy⟩
  · exact Or.inl ((zero_open μ D op hd h hr).mp hz)
  obtain ⟨heq,hl,_⟩ := pair_step_back μ D op hd h hc hx hy
  have hx' := hl.resolve_left hr.ne
  exact Or.inr ⟨x,y,hc,hx',by rw [← heq, hx']⟩

theorem extremal_full (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hr : internal D μ = 1) :
    extremal (op.uncross μ) D ↔ thinAtoms μ ∨ atomicPair μ D := by
  have hz := prob_full_zero μ D op hd h hr
  constructor
  · intro he
    by_cases h0 : prob (op.uncross μ) = 0
    · exact Or.inl (hz.mp h0)
    obtain ⟨x,y,hc,hx,hy⟩ := Or.resolve_left he h0
    obtain ⟨heq,_,hh⟩ := pair_step_back μ D op hd h hc hx hy
    refine Or.inr ⟨x,y,hc,?_,heq,hh⟩
    apply lt_of_le_of_ne (point_nonneg μ x)
    intro he'
    have hx0 := (point_step_zero μ D op hd h (data D h hc).1).mpr he'.symm
    apply h0
    rw [twins_prob _ D op hd h hc hx hy, hx0]
    norm_num
  rintro (ht | hp)
  · exact Or.inl (hz.mpr ht)
  exact Or.inr (atomic_pair_step μ D op hd h hr hp)

theorem extremal_next (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    extremal (op.uncross μ) D ↔ eventualEquality μ D := by
  rcases (internal_le D μ).eq_or_lt with hr | hr
  · rw [extremal_full μ D op hd h hr, eventualEquality]
    simp [hr]
  rw [extremal_open μ D op hd h hr, eventualEquality]
  simp [hr, hr.ne]

theorem after_first (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    internal D (op.uncross μ) < 1 ∨ prob (op.uncross μ) = 0 := by
  rcases (prob_nonneg μ).eq_or_lt with hz | hp
  · exact Or.inr (zero_forward μ D op hd h hz.symm)
  left
  rw [internal_step μ D op hd h]
  linarith only [internal_le D μ,hp]

theorem extremal_iterate (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    extremal (op.iterate μ (n+1)) D ↔ eventualEquality μ D := by
  induction n with
  | zero =>
    rw [op.iterate_succ]
    exact extremal_next μ D op hd h
  | succ n ih =>
    rw [← ih, op.iterate_succ μ (n+1)]
    have hb := after_first (op.iterate μ n) D op hd h
    rw [← op.iterate_succ] at hb
    rcases hb with hr | hz
    · exact extremal_open _ D op hd h hr
    have he : extremal (op.iterate μ (n+1)) D := Or.inl hz
    exact ⟨fun _ => he, extremal_forward _ D op hd h⟩

end LinearRate.RankTwo
