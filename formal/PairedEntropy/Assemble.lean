import PairedEntropy.Inputs

/-! The only dependence of the angular and accuracy thresholds on the scale is explicit. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K F G : Type*} [Fintype Ω] [Fintype I] [Fintype K] [Fintype F] [Fintype G]
  {l m : ℕ} {n b d s q η ε A B R M a : ℝ}
  (T : Tilt Ω I (duration l m)) (Y : ℕ → ℕ → Ω → K)
  (source : Ω → F) (angle : ℕ → Ω → G) (noise : Ω → Prop)

variable (U : Ready l m n b d s q η R A)
    (W : Inputs T Y source angle noise n b d s q η ε A B R M a)
    (hd : 1 ≤ d) (he : 0 < ε) (hA : 0 ≤ A) (hB : 0 < B)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (ha : 0 < a)

include U W hd he hA hB hR hM ha

omit [Fintype F] [Fintype G] in
theorem build_data :
    Data T (Plan.reversed l m) Y source angle noise d b ε (threshold b d)
      (productCost d b A) B (spatialGain l m n b s η R) (angularGain m b q η) (rootCost m b d R) R
      (allowance m b a M) (allowance m b a M) (allowance m b a M) := by
  have E := input_tails U hR ha hM
  have h₁ := U.clock.step.le
  have h₂ := U.dim
  have h₃ : 0 ≤ productCost d b A :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hd) h₁) hA
  have h₄ : 0 ≤ rootCost m b d R := by unfold rootCost; positivity
  exact ⟨h₂,h₁,h₃,he,exp_pos _,(threshold_ok d b).le,hB,W.terminal,W.tail,W.fanout,W.direction,
    ⟨h₄,E.x_lower,W.source_ref,W.source_root,W.spatial⟩,fun i hi =>
      ⟨hR,E.z_lower,W.pin_ref i hi,W.pin_root i hi,W.angular i hi⟩,W.counts⟩

theorem assembled :
    T.delta ≤ B*(1+2*prefactor d M (threshold b d)/η)*exp (-(rate l d b ε η a)*n) ∧
    ∀ (C : ℝ), 0 ≤ C → ∀ f : Ω → ℝ, (∀ x, T.E x → (f x)^2 ≤ C^2 * T.A 0 x) →
    T.μ.ev (fun x => if T.E x then |f x| else 0) ≤
      C * √(B*(1+2*prefactor d M (threshold b d)/η))*exp (-(rate l d b ε η a/2)*n) := by
  have D := build_data T Y source angle noise U W hd he hA hB hR hM ha
  have E := input_tails U hR ha hM
  exact ⟨band_energy T Y D U E, fun _ hc f hf => band_observation T Y D U E hc f hf⟩

end PairedEntropy
