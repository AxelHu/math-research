import ChainDynamics.Stability.Law
import ChainDynamics.Strong

/-! Marginal preservation forces the output of each perturbed law
onto the same prefix chain. On the chain, the alternating modular
function is an event indicator. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Boolean

open MeasureTheory Filter Finset

variable {d : ℕ}

def output (A : X d) := (D d).retract (op d) (hd d) (law A)

theorem output_law (A : X d) :
    ∃ s : Finset (X d), ChainLimit (op d) (law A) (output A) s := by
  obtain ⟨s, hs, _⟩ := (D d).retract_limit (op d) (law A) (hd d)
  exact ⟨s, hs⟩

theorem invariant (A : X d) (f : X d → ℝ)
    (hm : ∀ x y, f (x ⊓ y) + f (x ⊔ y) = f x + f y) :
    (∫ x, f x ∂(output A : Measure (X d))) = ∫ x, f x ∂(law A : Measure (X d)) := by
  obtain ⟨_, h⟩ := output_law A
  have h₁ := h.improves_integrable (D d) (measurable_of_countable f)
    (fun x y => (hm x y).le) (test f _)
  have hn : Submodular (fun x => -f x) := by
    intro x y
    linarith [hm x y]
  have h₂ := h.improves_integrable (D d) (measurable_of_countable _) hn (test _ _)
  rw [integral_neg, integral_neg] at h₂
  exact le_antisymm h₁ (neg_le_neg_iff.mp h₂)

theorem output_initial (A : X d) :
    ∀ᵐ x ∂(output A : Measure (X d)), isInitial x := by
  obtain ⟨s, h⟩ := output_law A
  have hfull : ∀ᵐ x ∂(output A : Measure (X d)), x ∈ s := h.full
  filter_upwards [hfull] with x hx
  intro i j hij hj
  by_contra hi
  have hlt : i < j := lt_of_le_of_ne hij (fun he => hi (he.symm ▸ hj))
  have hb : j < d := mem_range.mp (x.property hj)
  have hdec := decreasing_digits A hlt hb
  rw [← invariant A _ (digit_modular i), ← invariant A _ (digit_modular j)] at hdec
  apply hdec.not_ge
  apply integral_mono_ae (test _ _) (test _ _)
  filter_upwards [hfull] with y hy
  by_cases hyi : i ∈ y.val
  · have hyj : j ∈ y.val := by
      rcases h.ordered x hx y hy with hxy | hyx
      · exact hxy hj
      · exact (hi (hyx hyi)).elim
    simp [digit, hyi, hyj]
  · by_cases hyj : j ∈ y.val <;> simp [digit, hyi, hyj]

theorem output_event (A : X d) :
    (∫ x, event x ∂(output A : Measure (X d))) =
      ∫ x, alternating x ∂(law A : Measure (X d)) := by
  rw [← invariant A _ alternating_modular]
  apply integral_congr_ae
  filter_upwards [output_initial A] with x hx
  exact event_initial x hx

theorem event_bound (μ ν : ProbabilityMeasure (X d)) :
    (∫ x, event x ∂(μ : Measure (X d))) - (∫ x, event x ∂(ν : Measure (X d))) ≤ tv μ ν := by
  have h₀ (x : X d) : 0 ≤ event x := by unfold event; split_ifs <;> norm_num
  have h₁ (x : X d) : event x ≤ 1 := by unfold event; split_ifs <;> norm_num
  have h := tv_integral μ ν (measurable_of_countable _) h₀ h₁ zero_le_one
  rw [sub_zero, mul_one] at h
  exact (le_abs_self _).trans h

theorem expansion_lower (d : ℕ) :
    (d : ℝ) * delta d ≤ tv (output (positive d)) (output (negative d)) := by
  apply le_trans _ (event_bound _ _)
  rw [output_event, output_event, law_difference, alternating_gap, mul_comm]

theorem comparison_lower (hd' : 2 ≤ d) :
    (1 + ((d / 2 : ℕ) : ℝ)) * delta d ≤ tv (law (negative d)) (output (negative d)) := by
  apply le_trans _ (event_bound _ _)
  rw [output_event, law_integral, law_integral, event_negative hd', alternating_negative]
  have he : (∑ j ∈ range (d + 1), event (initialPart d j)) =
      ∑ j ∈ range (d + 1), alternating (initialPart d j) :=
    sum_congr rfl fun j _ => event_initial _ (isInitial_part d j)
  rw [he]
  exact le_of_eq (by ring)

end AnalyticSpectrum.Uncross.Boolean
