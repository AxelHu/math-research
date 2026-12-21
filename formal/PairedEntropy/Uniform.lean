import PairedEntropy.Assemble

/-! Uniformity at all sufficiently large frequencies, including all finite trees on the current frequency. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


open Filter

theorem eventual_paired {l k : ℕ} {d s q η ε A B R M a : ℝ}
    (U : Fixed l k d s q η A) (he : 0 < ε) (hA : 0 ≤ A) (hB : 0 < B)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (ha : 0 < a) :
    0 < rate l d (bits k) ε η a ∧
      ∀ᶠ n : ℕ in atTop,
        let m := rounds l k n
        let b := bits k
        let c := rate l d b ε η a
        let H := B*(1+2*prefactor d M (threshold b d)/η)
        ∀ (Ω I K F G : Type*) [Fintype Ω] [Fintype I] [Fintype K] [Fintype F] [Fintype G]
          (T : Tilt Ω I (duration l m)) (Y : ℕ → ℕ → Ω → K)
          (source : Ω → F) (angle : ℕ → Ω → G) (noise : Ω → Prop),
          Inputs T Y source angle noise (bits n) b d s q η ε A B R M a →
          T.delta ≤ H * exp (-c * bits n) ∧
          ∀ (C : ℝ), 0 ≤ C → ∀ f : Ω → ℝ, (∀ x, T.E x → (f x)^2 ≤ C^2 * T.A 0 x) →
          T.μ.ev (fun x => if T.E x then |f x| else 0) ≤ C * √H * exp (-(c/2)*bits n) := by
  refine ⟨rate_pos _ _ _ (zero_le_one.trans U.dim) U.eta ha,?_⟩
  filter_upwards [eventual_budget U R] with n hn
  intro m b c H Ω I K F G i₁ i₂ i₃ i₄ i₅ T Y source angle noise W
  exact assembled T Y source angle noise hn W U.dim he hA hB hR hM ha

theorem exp_bits (n : ℕ) (c : ℝ) : exp (-c*bits n) = two (-c*n) := by
  rw [bits,two,rpow_def_of_pos (by norm_num)]
  congr 1
  ring

end PairedEntropy
