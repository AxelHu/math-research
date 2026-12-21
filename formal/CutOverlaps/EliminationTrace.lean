import CutOverlaps.EliminationPlane

/-! Graph equations on the original real interval are
sufficient. No polynomial equations on an auxiliary
complex enlargement appear in the hypotheses. -/

noncomputable section
open Set Filter Topology MvPolynomial MobiusOverlaps.Cuts
namespace CutOverlaps.Elimination
open Components Geometric Lift

variable {A : Type*} {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ}

def RealLetters (f : A → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ i, ∃ d : ℕ, ∃ p : Poly, p ≠ 0 ∧ p ∈ box d d 0 ∧
    ∀ x ∈ I, eval ![(x:ℂ),(f i x:ℂ),0] p = 0

theorem RealLetters.line (letters : RealLetters f I) (t : Trace f g I) :
    Letters g (Lift.line I) := by
  intro i
  obtain ⟨d,p,ne,size,eq⟩ := letters i
  refine ⟨d,p,ne,size,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [t.eq i x hx]
  exact eq x hx

variable [MeasurableSpace A] {r : Realized f I Unit} {q : Realized g J Unit}

theorem RealLetters.seed (letters : RealLetters f I) (h : Aligned r q) :
    Seed g q.core := by
  obtain ⟨x,hx⟩ := h.nontrivial
  have mem : (x:ℂ) ∈ Lift.line I := ⟨x,interior_subset hx,rfl⟩
  refine ⟨x,h.inside mem,Lift.line I,letters.line h.trace,?_⟩
  have t : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun e => hy (Complex.ofReal_injective e)
  have near : ∀ᶠ y in 𝓝 x, y ∈ I := mem_interior_iff_mem_nhds.mp hx
  apply t.frequently
  exact ((near.filter_mono nhdsWithin_le_nhds).mono fun y hy => ⟨y,hy,rfl⟩).frequently

end CutOverlaps.Elimination
