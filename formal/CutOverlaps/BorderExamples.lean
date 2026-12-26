import CutOverlaps.BorderAttainment
import CutOverlaps.BorderLimit
import CutOverlaps.BorderQuarter

/-! The same example separates simultaneous finite overlap from a positive limiting average intersection. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
variable {m k J : ℕ}

open Cost.Sharp.Intersection

theorem SectionBounds.pairwise {T : Type*} [MeasurableSpace T] {p : Law T}
    {δ : ℝ} {Φ : ℝ → ℝ} {D : Stream T × Stream T → ℝ}
    (h : SectionBounds p m J δ Φ D) : PairwiseOverlap p := by
  have d : Density p D := ⟨h.measurable,h.nonnegative,h.density⟩
  obtain ⟨Y,y,c⟩ := h.simultaneous
  refine d.finite y ?_
  rintro F ⟨z,hz⟩ f s
  obtain ⟨ν,a,_,b,_⟩ := c F f (p.right z) (fun x hx => s x hx z hz)
  exact ⟨ν,b,a⟩

/-- The order of the quantifiers is essential. The example has a single
conull set for all finite collections, yet in each active state the
expected mass of the intersection decreases to zero. -/
theorem attain_vanishing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hd : Module.finrank ℝ E = m*k+1)
    {Φ : ℝ → ℝ} (hΦ : FiniteYoung Φ) {δ : ℝ} (hδ : 0 < δ) (hj : 1 ≤ J) :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : Fintype T) (_ : Nonempty T)
      (_ : MeasurableSingletonClass T) (g : SimInput T E) (p : Law T),
      Function.Injective g.f ∧ Cost.Spans g ∧ Cost.Full p ∧
      (∃ a b : ℕ, 0 < a ∧ a < b ∧ ∀ x, g.r x = (a:ℝ) / b) ∧
      (p.active.Finite ∧ p.active.ncard = m) ∧
      Cost.B p g.system = Module.finrank ℝ E ∧ Cost.actual p g.system = (k:ℝ)+1 ∧
      g.system.Conclusion p ∧ (∃ D, SectionBounds p m J δ Φ D) ∧
      ¬ MemLp (Touch.h p) ∞ (joint p.μ 0) ∧
      ∀ s ∈ p.active, (∀ j, 0 < w p s j) ∧ Tendsto (w p s) atTop (𝓝 0) := by
  obtain ⟨T,i,j,n,b,g,p,inj,span,full,ratio,⟨fin,c⟩,top,dim,con,D,h⟩ :=
    attain E (by omega : 1 ≤ m) hk hd hΦ hδ hj
  have two : 2 ≤ p.active.ncard := c.symm ▸ hm
  have eq : Module.finrank ℝ E = p.active.ncard*k+1 := by rw [c,hd]
  refine ⟨T,i,j,n,b,g,p,inj,span,full,ratio,⟨fin,c⟩,top,dim,con,⟨D,h⟩,?_,?_⟩
  · intro bound
    exact dim.not_gt (Cost.Sharp.boundary full span bound top two hk eq)
  exact fun _ hs => sharp_example full span fin h.pairwise top two hk eq dim.le hs
end CutOverlaps.History.Junction.Border
end
