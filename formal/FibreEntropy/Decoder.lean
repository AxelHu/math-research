import FibreEntropy.Information

/-!
# Coding a finite observation given another observation

A pointwise decoder and any normalized weights on its reports suffice.
The auxiliary report does not need to be a measurable partition. Its
description length only has to admit an integrable majorant.
-/

open MeasureTheory Real Filter

namespace FibreEntropy
noncomputable section

variable {Ω α β γ : Type*}

theorem decoder_exists [Nonempty α] {f : Ω → α} {g : Ω → β} {c : Ω → γ}
    (h : ∀ x y, g x = g y → c x = c y → f x = f y) :
    ∃ D : β → γ → α, ∀ x, D (g x) (c x) = f x := by
  classical
  let R := fun b z => ∃ y, g y = b ∧ c y = z
  let D := fun b z => if hr : R b z then f (Classical.choose hr) else Classical.arbitrary α
  refine ⟨D, ?_⟩
  intro x
  have hx : R (g x) (c x) := ⟨x, rfl, rfl⟩
  dsimp only [D]
  rw [dif_pos hx]
  exact h _ _ (Classical.choose_spec hx).1 (Classical.choose_spec hx).2

variable [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → α} {g : Ω → β}
    {c : Ω → γ} {w : γ → ℝ} {C : Ω → ℝ}

theorem decoding_entropy [Nonempty α] (hf : Observation f) (hg : Observation g)
    (h : ∀ x y, g x = g y → c x = c y → f x = f y)
    (hw : ∀ z, 0 < w z) (hs : ∑ z, w z ≤ 1)
    (hi : Integrable C μ) (hC : ∀ x, -log (w (c x)) ≤ C x) :
    entropy μ f - entropy μ g ≤ ∫ x, C x ∂μ := by
  classical
  obtain ⟨D, hD⟩ := decoder_exists h
  let p := fun i b z => if D b z = i then mass μ g b * w z else 0
  let r := fun i => ∑ b, ∑ z, p i b z
  have hp : ∀ i b z, 0 ≤ p i b z := by
    intro i b z
    dsimp only [p]
    split
    · exact mul_nonneg (mass_nonneg _ _ _) (hw z).le
    · exact le_rfl
  have hr : ∀ i, 0 ≤ r i :=
    fun i => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun z _ => hp i b z))
  have hsum : ∑ i, r i ≤ 1 := by
    calc
      _ = ∑ b, ∑ z, mass μ g b * w z := by
        unfold r
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        simp [p]
      _ = (∑ b, mass μ g b) * ∑ z, w z := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ ≤ 1 := by rw [hg.sum_mass, one_mul]; exact hs
  have hpoint : ∀ x, mass μ g (g x) * w (c x) ≤ r (f x) := by
    intro x
    have h₀ : mass μ g (g x)*w (c x) = p (f x) (g x) (c x) := by simp [p, hD x]
    rw [h₀]
    refine (Finset.single_le_sum (fun z _ => hp _ _ z) (Finset.mem_univ (c x))).trans ?_
    exact Finset.single_le_sum
      (fun b _ => Finset.sum_nonneg (fun z _ => hp _ b z)) (Finset.mem_univ (g x))
  have hpos := mass_positive_ae μ g
  have hpos' : ∀ᵐ x ∂μ, 0 < r (f x) :=
    hpos.mono fun x hx => (mul_pos hx (hw (c x))).trans_le (hpoint x)
  apply sub_le_iff_le_add'.mpr
  refine (hf.cross_entropy hr hsum hpos').trans ?_
  have hint := hg.integrable μ (fun b => -log (mass μ g b))
  rw [hg.entropy_eq μ, ← integral_add hint hi]
  refine integral_mono_ae (hf.integrable μ (fun i => -log (r i))) (hint.add hi) ?_
  filter_upwards [hpos] with x hx
  have hlog := Real.log_le_log (mul_pos hx (hw _)) (hpoint x)
  rw [Real.log_mul hx.ne' (hw _).ne'] at hlog
  change -log (r (f x)) ≤ -log (mass μ g (g x)) + C x
  linarith [hC x]

end
end FibreEntropy
