import CutOverlaps.SignalPrice

/-! Screening against the conditional mixture. A test for one
proposal is averaged over competing spellings, so the number
of competitors does not multiply the false probability. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal
open Cells Components Decision

variable {Ω M : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M] {μ : Measure Ω}
    {X O R : Cells Ω} {F : Ω → M} {r β ε t : ℝ}

abbrev Knows (X : Cells Ω) (F : Ω → M) := Decision.Indexing X F

def near (F : Ω → M) (r : ℝ) (x : Ω) := {y | dist (F y) (F x) < r}

def light (μ : Measure Ω) (R : Cells Ω) (F : Ω → M) (r ε : ℝ) :=
  {x | μ.real (R.atPoint x ∩ near F r x) ≤ μ.real (R.atPoint x) * ε}

def Tests (μ : Measure Ω) (X O R : Cells Ω) (F : Ω → M) (r β ε : ℝ) :=
  ∀ x, ∃ E, ∃ m : MeasurableSet E, O.refines (flag E m) ∧
    β * μ.real (X.atPoint x) ≤ μ.real (X.atPoint x ∩ E) ∧
    ∀ y ∈ R.atPoint x, r ≤ dist (F y) (F x) →
      μ.real (X.atPoint y ∩ E) ≤ ε * μ.real (X.atPoint y)

theorem light_stable (h : X.refines R) (known : Knows X F) :
    Stable X (light μ R F r ε) := by
  intro x hx y hy
  simp only [light,near,mem_setOf_eq,R.stable (h x hy),known x y hy]
  exact hx

theorem far_stable (h : X.refines R) (known : Knows X F) (x : Ω) (r : ℝ) :
    Stable X (R.atPoint x \ near F r x) := by
  intro y hy z hz
  refine ⟨(R.stable hy.1) ▸ h y hz,?_⟩
  change ¬dist (F z) (F x) < r
  rw [known y z hz]
  exact hy.2

variable [IsFiniteMeasure μ]

theorem mixture (h : X.refines R) (known : Knows X F) {x : Ω}
    (hx : x ∈ light μ R F r ε) (nn : 0 ≤ ε) {E : Set Ω} (mE : MeasurableSet E)
    (test : ∀ y ∈ R.atPoint x, r ≤ dist (F y) (F x) →
      μ.real (X.atPoint y ∩ E) ≤ ε * μ.real (X.atPoint y)) :
    μ.real (R.atPoint x ∩ E) ≤ μ.real (R.atPoint x) * (ε+ε) := by
  let D := R.atPoint x \ near F r x
  have st : Stable X D := far_stable h known x r
  have far : μ.real (E ∩ D) ≤ ε * μ.real D := by
    have bound := st.aggregate (μ := μ) (T := univ) (u := 1) (v := ε)
      st.measurable mE MeasurableSet.univ (ae_of_all _ fun _ => mem_univ _) (by
        intro y hy _
        rw [one_mul,univ_inter,inter_comm]
        exact test y hy.1 (not_lt.mp hy.2))
    rwa [one_mul,univ_inter] at bound
  have sub : R.atPoint x ∩ E ⊆ (R.atPoint x ∩ near F r x) ∪ E ∩ D := by
    intro y hy
    by_cases hit : y ∈ near F r x
    · exact Or.inl ⟨hy.1,hit⟩
    exact Or.inr ⟨hy.2,hy.1,hit⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [mul_add]
  refine add_le_add hx (far.trans ?_)
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_right (measureReal_mono diff_subset) nn

theorem light_price (h : X.refines R) (known : Knows X F)
    (tests : Tests μ X O R F r β (tolerance t / 2)) (nt : 0 ≤ t)
    {x : Ω} (hx : x ∈ light μ R F r (tolerance t / 2)) :
    β*t*μ.real (X.atPoint x) ≤ row μ X O R (X.atPoint x) + μ.real (X.atPoint x) := by
  obtain ⟨_,m,read,hit,off⟩ := tests x
  have pay := mixture h known hx (half_pos (tolerance_pos t)).le m off
  rw [add_halves] at pay
  exact rare μ h x m read nt hit pay

end CutOverlaps.Signal
