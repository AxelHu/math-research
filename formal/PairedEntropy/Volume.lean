import PairedEntropy.Endpoint

/-! The observed density may be small on some near labels. Charge their original-law mass by reference volume. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω F I : Type*} [Fintype Ω] [Fintype F] (μ : Law Ω) (f : Ω → F)

def nearVolume (s : Finset F) (w : F → ℝ) := ∑ t ∈ s, w t

theorem small_labels (s : Finset F) (w : F → ℝ) (hw : ∀ t, 0 ≤ w t) (c : ℝ) :
    μ.mass (fun x => f x ∈ s ∧ μ.massAt f x ≤ exp (-c)*w (f x)) ≤
      exp (-c)*nearVolume s w := by
  let q := μ.read f
  let A t := t ∈ s ∧ q.w t ≤ exp (-c)*w t
  change μ.mass (fun x => A (f x)) ≤ _
  rw [← μ.read_mass f A,nearVolume,mul_sum]
  have he : (∑ t ∈ s, exp (-c)*w t) = ∑ t, if t ∈ s then exp (-c)*w t else 0 := by simp
  rw [he]
  apply sum_le_sum
  intro t _
  by_cases h : A t
  · rw [if_pos h,if_pos h.1]
    exact h.2
  rw [if_neg h]
  split
  · exact mul_nonneg (exp_pos _).le (hw _)
  · exact le_rfl

theorem density_transfer (E : Ω → Prop) (g : Ω → I) (hg : Refines f g)
    (s : Finset F) (w : F → ℝ) {A c e : ℝ} (hw : ∀ t, 0 ≤ w t)
    (h : ∀ x, 0 < μ.w x → E x → f x ∈ s →
      μ.massAt g x ≤ exp (-A-c)*w (f x))
    (ht : μ.mass (fun x => f x ∉ s) ≤ e) :
    μ.mass (over μ E f g A) ≤ e + exp (-c)*nearVolume s w := by
  let B x := f x ∈ s ∧ μ.massAt f x ≤ exp (-c)*w (f x)
  have hq : μ.mass (over μ E f g A) ≤ μ.mass (fun x => f x ∉ s ∨ B x) := by
    rw [← Law.ev_indicator,← Law.ev_indicator]
    apply μ.ev_mono
    intro x hx
    by_cases ha : over μ E f g A x
    · have hb : f x ∉ s ∨ B x := by
        by_cases hn : f x ∈ s
        · refine .inr ⟨hn,?_⟩
          have hl := ha.2
          rw [μ.fibre_child hg hx rfl,lt_div_iff₀ (μ.massAt_pos f hx)] at hl
          have hu := h x hx ha.1 hn
          rw [sub_eq_add_neg,exp_add,mul_assoc] at hu
          exact (le_of_mul_le_mul_left (hl.le.trans hu) (exp_pos _))
        · exact .inl hn
      rw [mark,mark,if_pos ha,if_pos hb]
    · rw [mark,if_neg ha]
      exact mark_nonneg _
  exact hq.trans ((μ.mass_or _ _).trans (add_le_add ht (small_labels μ f s w hw c)))

end PairedEntropy
