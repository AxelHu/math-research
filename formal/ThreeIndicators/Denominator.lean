import ThreeIndicators.Ordered

/-! The supremum over measurable disjoint allocations is a six-order maximum. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T U V E F G : Set Ω}
variable {D x y z : ℝ}

def pairCost (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) : ℝ :=
  max (priorityCost μ x y z T U V) (priorityCost μ x z y T V U)

def best (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) : ℝ :=
  max (max (pairCost μ x y z T U V) (pairCost μ y z x U V T)) (pairCost μ z x y V T U)

theorem best_le : best μ x y z T U V ≤ D ↔ Dominates μ D x y z T U V := by
  simp only [best,pairCost,max_le_iff]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · intro h
    exact ⟨⟨⟨h.ijk,h.ikj⟩,h.jki,h.jik⟩,h.kij,h.kji⟩

theorem max_in {a b : ℝ} {S : Set ℝ} (ha : a ∈ S) (hb : b ∈ S) : max a b ∈ S := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem pairCost_mem (μ : Measure Ω) (x y z : ℝ)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    pairCost μ x y z T U V ∈ assignments μ x y z T U V := by
  apply max_in
  · exact ⟨_,_,_,priority_allocation hT hU hV,rfl⟩
  · exact ⟨_,_,_,(priority_allocation hT hV hU).flip,cost_flip μ x z y _ _ _⟩

theorem rotate_mem {a : ℝ} (h : a ∈ assignments μ y z x U V T) :
    a ∈ assignments μ x y z T U V := by
  obtain ⟨E,F,G,he,rfl⟩ := h
  exact ⟨_,_,_,he.rotate.rotate,(cost_rotate μ x y z G E F).symm⟩

theorem best_mem (μ : Measure Ω) (x y z : ℝ)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    best μ x y z T U V ∈ assignments μ x y z T U V :=
  max_in (max_in (pairCost_mem μ x y z hT hU hV) (rotate_mem (pairCost_mem μ y z x hU hV hT)))
    (rotate_mem (rotate_mem (pairCost_mem μ z x y hV hT hU)))

variable [IsFiniteMeasure μ]

theorem Dominates.upper (h : Dominates μ D x y z T U V)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (ha : Allocation T U V E F G) :
    cost μ x y z E F G ≤ D := by
  rcases le_total (y^2*μ.real F) (x^2*μ.real E) with h₁|h₁
  · rcases le_total (z^2*μ.real G) (y^2*μ.real F) with h₂|h₂
    · exact (ordered_cost hT hU hV ha h₁ h₂).trans h.ijk
    rcases le_total (z^2*μ.real G) (x^2*μ.real E) with h₃|h₃
    · rw [cost_flip]
      exact (ordered_cost hT hV hU ha.flip h₃ h₂).trans h.ikj
    rw [← cost_rotate μ z x y G E F]
    exact (ordered_cost hV hT hU ha.rotate.rotate h₃ h₁).trans h.kij
  · rcases le_total (z^2*μ.real G) (x^2*μ.real E) with h₂|h₂
    · rw [cost_rotate,cost_flip]
      exact (ordered_cost hU hT hV ha.rotate.flip h₁ h₂).trans h.jik
    rcases le_total (z^2*μ.real G) (y^2*μ.real F) with h₃|h₃
    · rw [cost_rotate]
      exact (ordered_cost hU hV hT ha.rotate h₃ h₂).trans h.jki
    rw [← cost_rotate μ z x y G E F,cost_flip]
    exact (ordered_cost hV hU hT ha.rotate.rotate.flip h₃ h₁).trans h.kji

theorem assignment_maximum (μ : Measure Ω) [IsFiniteMeasure μ] (x y z : ℝ)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    IsGreatest (assignments μ x y z T U V) (best μ x y z T U V) := by
  refine ⟨best_mem μ x y z hT hU hV,?_⟩
  rintro _ ⟨E,F,G,ha,rfl⟩
  exact (best_le.mp le_rfl).upper hT hU hV ha

theorem maximum_bound (μ : Measure Ω) [IsFiniteMeasure μ] (x y z : ℝ)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    assignmentBound (sSup (assignments μ x y z T U V)) x y z (regions μ T U V) := by
  rw [(assignment_maximum μ x y z hT hU hV).csSup_eq,covers_iff μ _ _ _ _ hT hU hV]
  exact best_le.mp le_rfl

end ThreeIndicators
