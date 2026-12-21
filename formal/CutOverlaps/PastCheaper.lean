import CutOverlaps.PastFunded

/-! An information tail bound by a prefix tree, directly in
probability. Summing over output cells costs no counting factor:
we compare to the mass of that very cell. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Components Finset
variable {A : Type*} {a : ℕ} (g : Word A a → ℝ)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem cheaper (C : Cells (Path A)) (G : Set (Path A)) (mG : MeasurableSet G)
    (m : ℕ) (t b : ℝ) (tree : ∀ x, branch g (G ∩ C.atPoint x) m)
    (paid : ∀ x ∈ G, b+t+bill g m x ≤ information p (m*a) x) :
    p.law.real (caught C (stale p.law t)) ≤ p.law.real Gᶜ + tolerance b := by
  let E := caught C (stale p.law t)
  have me : MeasurableSet E := caught_meas C _ (stale_known _ _ _)
  have bound : p.law.real (G ∩ E) ≤ tolerance b := by
    have units : ∑ U ∈ C.parts, p.law.real U = 1 := by
      simpa only [Set.univ_inter,probReal_univ] using C.mass_sum p.law MeasurableSet.univ
    rw [← C.mass_sum p.law (mG.inter me)]
    conv_rhs => rw [← mul_one (tolerance b),← units,mul_sum]
    refine sum_le_sum fun U hU => ?_
    have nn := mul_nonneg (tolerance_pos b).le (measureReal_nonneg (μ := p.law) (s := U))
    rcases (G ∩ E ∩ U).eq_empty_or_nonempty with z|live
    · rw [z,measureReal_empty]
      exact nn
    obtain ⟨x,⟨_,hx⟩,hu⟩ := live
    change bits (p.law.real (C.atPoint x)) < t at hx
    rw [C.eq_of_mem hU hu] at hx
    rcases (measureReal_nonneg (μ := p.law) (s := U)).eq_or_lt with z|pos
    · exact (measureReal_mono Set.inter_subset_right).trans (z.symm.le.trans nn)
    have low : tolerance t ≤ p.law.real U :=
      (Ball.order (tolerance_pos t) pos).mp (by rw [Angles.bits_tolerance]; exact hx.le)
    have e := tree_mass g p (tree x) (B := b+t) (fun y hy => paid y hy.1)
    rw [C.eq_of_mem hU hu,Grid.tolerance_add] at e
    refine (measureReal_mono (show G ∩ E ∩ U ⊆ G ∩ U from
      fun _ h => ⟨h.1.1,h.2⟩)).trans (e.trans ?_)
    exact mul_le_mul_of_nonneg_left low (tolerance_pos _).le
  have incl : E ⊆ Gᶜ ∪ (G ∩ E) := fun x hx =>
    if h : x ∈ G then .inr ⟨h,hx⟩ else .inl h
  exact (measureReal_mono incl).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bound))

end CutOverlaps.Dictionary.Past
