import IrregularPins.Margin

/-! Finite geometric data for a band. The two laws and all histories are explicit. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable (X Θ F I U B O : Type*) [Fintype X] [Fintype Θ] [Fintype F] [Fintype I]
  [Fintype U] [Fintype B] [Fintype O]

/-- The geometric inputs are finite-set counts, original-law tails, the
history schedule and the mean loss of selected labels. At a cheap logarithmic
cost the data may choose their own block length and residue trees. -/
structure Model (n : ℕ) (d s t q ζ β η k C C₀ b : ℝ) where
  ρ : Law X
  κ : Law Θ
  steps : ℕ
  T : Tilt (X × Θ) O steps
  product : T.μ = ρ.pair κ
  terminal : ∀ x, T.A steps x ≤ b
  Y : ℕ → X × Θ → U
  V : ℕ → Θ → B
  e : ℝ
  view : Readings ρ κ T.E Y V (n/2) (3*n/4) (bits n) d q ζ β e
    (exp (k*bits n)) (η*bits n) (η*bits n) C
  known : Refines Prod.snd (T.cell 0)
  provide :
    let a := bucket κ V q ζ (bits n) (n/2)
    let hk : Known (T.cell 0) (pin a) := fun _ _ h => congrArg a (known _ _ h)
    ∀ j : Option (Fin (n/2+1)),
      let T₀ := part T (pin a) hk j
      ∀ h₀ : 0 < T₀.delta, log (b/T₀.delta) ≤ k*bits n →
        Nonempty (Rows F I ρ κ (T₀.law h₀) T₀.E (Y (n/2)) (Y (3*n/4)) (V (n/2))
          (d-1) s t (bits n) (exp (k*bits n)) (η*bits n) (η*bits n) (η*bits n)
          C₀ (η*bits n))

variable {X Θ F I U B O} {n : ℕ} {d s t q ζ β η k C C₀ b r : ℝ}

theorem Model.bound (P : Surface d s t q) (hz : 0 ≤ ζ) (hb : 0 ≤ β)
    (hg : 25*η < surplus d q ζ β) (hr : 0 ≤ r) (hr' : r ≤ η)
    (hn : 0 < n) (hk : k ≤ η) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hc : 0 < b)
    (hf : q*log 2 ≤ η*bits n) (h₁ : C ≤ η*bits n) (h₂ : C₀ ≤ η*bits n)
    (M : Model X Θ F I U B O n d (s-2*r) (t-2*r) q ζ β η k C C₀ b) :
    M.T.delta ≤ (↑(n/2+2:ℕ):ℝ)*(b*exp (-(k*bits n))) := by
  have hdim : 1 ≤ d := by linarith [P.dim]
  have hA := mul_nonneg (hr.trans hr') (bits_pos hn).le
  exact single_band M.T M.product hc zero_lt_one M.terminal hdim hz hA hC hA hC₀
    (integer_stops hdim P.pos.le hb hn) M.view
    (fun _ _ h => congrArg (bucket M.κ M.V q ζ (bits n) (n/2)) (M.known _ _ h))
    M.provide (small_errors P hg hr hr' (bits_pos hn) hf
      (mul_le_mul_of_nonneg_right hk (bits_pos hn).le) h₁ h₂)

end IrregularPins
