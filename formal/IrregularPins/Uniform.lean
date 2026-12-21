import IrregularPins.Model
import PairedEntropy.Uniform

/-! Uniform frequency threshold for finite readings on and slightly below the surface. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


open Filter

variable {d s t q ζ β η r k C C₀ b : ℝ}

/-- One uniform cutoff for all finite label spaces and all admissible
dyadic readings at the given parameters. -/
def UniformBand (d s t q ζ β η k C C₀ b : ℝ) :=
  ∀ᶠ n : ℕ in atTop,
    ∀ (X Θ F I U B O : Type*) [Fintype X] [Fintype Θ] [Fintype F] [Fintype I]
      [Fintype U] [Fintype B] [Fintype O] (M : Model X Θ F I U B O n d s t q ζ β η k C C₀ b),
      M.T.delta ≤ b*two (-(k/2)*n) ∧
      ∀ (L : ℝ), 0 ≤ L → ∀ f : X × Θ → ℝ, (∀ x, M.T.E x → (f x)^2 ≤ L^2*M.T.A 0 x) →
        M.T.μ.ev (fun x => if M.T.E x then |f x| else 0) ≤ L * √b * two (-(k/4)*n)

theorem uniform (P : Surface d s t q) (hz : 0 ≤ ζ) (hb : 0 ≤ β)
    (hg : 25*η < surplus d q ζ β) (hr : 0 ≤ r) (hr' : r ≤ η)
    (hk : 0 < k) (hk' : k ≤ η) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hc : 0 < b) :
    UniformBand d (s-2*r) (t-2*r) q ζ β η k C C₀ b := by
  have he := hk.trans_le hk'
  filter_upwards [eventually_gt_atTop 0,bits_large he (q*log 2),bits_large he C,
    bits_large he C₀,class_absorption hk] with n hn hf h₁ h₂ ha
  intro X Θ F I U B O i₁ i₂ i₃ i₄ i₅ i₆ i₇ M
  have he₁ := (M.bound P hz hb hg hr hr' hn hk' hC hC₀ hc hf h₁ h₂).trans (ha b hc)
  refine ⟨by rwa [←exp_bits],?_⟩
  intro L hL f hf
  refine (M.T.evaluated hL f hf).trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt he₁) hL).trans_eq ?_)
  rw [sqrt_mul hc.le,← exp_half,← exp_bits,mul_assoc]
  congr 3
  ring

theorem strict_improvement (P : Surface d s t q) (hf : (⌊q⌋₊:ℝ) < q)
    (hb : 0 < β) (hz : 0 < ζ) (hz₀ : ζ < (1-weight (d-1))*q/16) :
    ∃ η r : ℝ, 0 < η ∧ 0 < r ∧ 8*r < η ∧
      d < (s-2*r)+(t-2*r) ∧ (⌊q⌋₊:ℝ) < q-3*r ∧
      8*r < β*zoomFraction d ζ ∧ 0 < s-2*r ∧ 0 < t-2*r ∧
      ∀ k C C₀ b : ℝ, 0 < k → k ≤ η → 0 ≤ C → 0 ≤ C₀ → 0 < b →
        UniformBand d (s-2*r) (t-2*r) q ζ β η k C C₀ b := by
  obtain ⟨η,r,hη,hg,hr,hr',hd,hq,hrb,hs,ht⟩ := P.pick hb hz hz₀ hf
  exact ⟨η,r,hη,hr,hr',hd,hq,hrb,hs,ht,
    fun _ _ _ _ => uniform P hz.le hb.le hg hr.le (by linarith only [hr,hr'])⟩

end IrregularPins
