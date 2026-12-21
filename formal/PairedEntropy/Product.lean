import PairedEntropy.Concrete

/-! Uniform binary-frequency estimate from shell and observation estimates on a finite product. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


open Filter

theorem eventual_product {l k : ℕ} {d s q η ε A B R M a : ℝ}
    (U : Fixed l k d s q η A) (he : 0 < ε) (hA : 0 ≤ A) (hB : 0 < B)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (ha : 0 < a) (ha' : a ≤ η/2) :
    0 < rate l d (bits k) ε η a ∧
      ∀ᶠ n : ℕ in atTop,
        let m := rounds l k n
        let b := bits k
        let c := rate l d b ε η a
        let H := B*(1+2*prefactor d M (threshold b d)/η)
        ∀ (X Θ I K F G : Type*) [Fintype X] [Fintype Θ] [Fintype I] [Fintype K]
          [Fintype F] [Fintype G] (T : Tilt (X × Θ) I (duration l m))
          (Y : ℕ → ℕ → X × Θ → K) (source : X × Θ → F) (V : ℕ → Θ → G)
          (noise : X × Θ → Prop) (ρ : Law X) (κ : Law Θ),
          Concrete (k:=k) T Y source V noise ρ κ n d s q η ε A B R M a →
          T.delta ≤ H * two (-c*n) ∧
          ∀ (C : ℝ), 0 ≤ C → ∀ f : X × Θ → ℝ, (∀ x, T.E x → (f x)^2 ≤ C^2 * T.A 0 x) →
          T.μ.ev (fun x => if T.E x then |f x| else 0) ≤ C * √H * two (-(c/2)*n) := by
  obtain ⟨h₁,h₂⟩ := eventual_paired U he hA hB hR hM ha
  refine ⟨h₁,?_⟩
  filter_upwards [h₂] with n hn
  intro m b c H X Θ I K F G i₁ i₂ i₃ i₄ i₅ i₆ T Y source V noise ρ κ W
  have h := from_concrete T Y source V noise ρ κ W (clock_bits l n k U.positive) ha ha' hM
  obtain ⟨hh,ht⟩ := hn _ _ _ _ _ T Y source (fun i => pinPrior (V i)) noise h
  rw [← exp_bits]
  refine ⟨hh,?_⟩
  intro C hc f hf
  rw [← exp_bits]
  exact ht C hc f hf

end PairedEntropy
