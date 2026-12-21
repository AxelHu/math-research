import PairedEntropy.Shells
import PairedEntropy.Choices

/-! Original-law control of the terminal angular cell, with top and bottom shells included. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {X Θ G K : Type*} [Fintype X] [Fintype Θ]

/-- The shell h=W contains the diagonal. A and H may include constants
from recentering and the coarse-to-fine pin volume ratio. -/
structure ShellInput (ρ : Law X) (κ : Law Θ) (E : X × Θ → Prop) (V : Θ → G)
    (g : X × Θ → K) (W : ℕ) (q η M : ℝ) : Prop where
  bounds : ∃ A H r : ℝ, 0 ≤ A ∧ 0 ≤ H ∧ 0 < r ∧
    A*H*(1/(1-exp (-r))) ≤ M * exp (η*bits W) ∧
    ∀ t, 0 < κ.w t → (∃ x, E (x,t)) →
      ∃ h : Θ → ℕ,
        (∀ u, 0 < (κ.fibre V (V t)).w u → h u ≤ W) ∧
        (∀ u, 0 < (κ.fibre V (V t)).w u →
          cap ρ E g t u ≤ A * exp (-((q-η)*log 2)*((W:ℝ)-h u))) ∧
        ∀ i ≤ W, (κ.fibre V (V t)).mass (fun u => h u = i) ≤
          H * exp (-((q-η)*log 2+r)*i)

theorem angular_tail {ρ : Law X} {κ : Law Θ} {E : X × Θ → Prop}
    {V : Θ → G} {g : X × Θ → K} {m k : ℕ} {q η M a : ℝ}
    (W : ShellInput ρ κ E V g (m*k) q η M) (ha : a ≤ η) (hM : 0 ≤ M) :
    (ρ.pair κ).mass (over (ρ.pair κ) E (pinPrior V) g (angularGain m (bits k) q η)) ≤
      M * exp (-a*(m*bits k)) := by
  obtain ⟨A,H,r,hA,hH,hr,hc,hs⟩ := W.bounds
  have hl := reverse_cap ρ κ E V g hA hH hr hs
  apply (pin_exception _ _ _ _ _ _).trans
  have hf : collision ρ κ E V g ≤
      M * exp (η*bits (m*k)) * exp (-((q-η)*log 2)*↑(m*k:ℕ)) := by
    apply hl.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hc (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left hf (exp_pos _).le).trans
  rw [mul_assoc M,← exp_add,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  have hh : 0 ≤ bits k := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have ht := mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hh)
  rw [exp_le_exp]
  unfold angularGain
  unfold bits at *
  push_cast
  linarith only [ht]

end PairedEntropy
