import CutOverlaps.DynamicTree

/-! A paid cell has absolute mass at most the tolerance of the
target score. Compare this to its own true mass, then sum. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Components

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem cell_bound (C : Cells Ω) (G : Set Ω) (mG : MeasurableSet G)
    (t b : ℝ) (bill : ∀ x, μ.real (G ∩ C.atPoint x) ≤ tolerance (b+t)) :
    μ.real (caught C (stale μ t)) ≤ μ.real Gᶜ + tolerance b := by
  let E := caught C (stale μ t)
  have me : MeasurableSet E := caught_meas C _ (stale_known _ _ _)
  have bound : μ.real (G ∩ E) ≤ tolerance b := by
    have units : ∑ U ∈ C.parts, μ.real U = 1 := by
      simpa only [Set.univ_inter,probReal_univ] using C.mass_sum μ MeasurableSet.univ
    rw [← C.mass_sum μ (mG.inter me)]
    conv_rhs => rw [← mul_one (tolerance b),← units,mul_sum]
    refine sum_le_sum fun U hU => ?_
    have nn := mul_nonneg (tolerance_pos b).le (measureReal_nonneg (μ := μ) (s := U))
    rcases (G ∩ E ∩ U).eq_empty_or_nonempty with z|live
    · rw [z,measureReal_empty]
      exact nn
    obtain ⟨x,⟨_,hx⟩,hu⟩ := live
    change bits (μ.real (C.atPoint x)) < t at hx
    rw [C.eq_of_mem hU hu] at hx
    rcases (measureReal_nonneg (μ := μ) (s := U)).eq_or_lt with z|pos
    · exact (measureReal_mono Set.inter_subset_right).trans (z.symm.le.trans nn)
    have low : tolerance t ≤ μ.real U :=
      (Ball.order (tolerance_pos t) pos).mp (by rw [Angles.bits_tolerance]; exact hx.le)
    have e := bill x
    rw [C.eq_of_mem hU hu,Grid.tolerance_add] at e
    refine (measureReal_mono (show G ∩ E ∩ U ⊆ G ∩ U from
      fun _ h => ⟨h.1.1,h.2⟩)).trans (e.trans ?_)
    exact mul_le_mul_of_nonneg_left low (tolerance_pos _).le
  have incl : E ⊆ Gᶜ ∪ (G ∩ E) := fun x hx =>
    if h : x ∈ G then .inr ⟨h,hx⟩ else .inl h
  exact (measureReal_mono incl).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bound))

variable {A ι : Type*} {a : ℕ} (g : ι → Word A a → ℝ) (u : Policy A ι a)
variable [MeasurableSpace A] [Nonempty A] (p : Process A)

theorem cheaper (C : Cells (Path A)) (G : Set (Path A)) (mG : MeasurableSet G)
    (m : ℕ) (t b : ℝ) (tree : ∀ x, branch g u (G ∩ C.atPoint x) m)
    (paid : ∀ x ∈ G, b+t+bill g u m x ≤ information p (m*a) x) :
    p.law.real (caught C (stale p.law t)) ≤ p.law.real Gᶜ + tolerance b :=
  cell_bound p.law C G mG t b fun x =>
    tree_mass g u p (tree x) (B := b+t) (fun y hy => paid y hy.1)

end CutOverlaps.Dictionary.Past.Dynamic
