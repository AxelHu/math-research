module

public import DigitShift

/-!
# A uniform lower bound at every tensor power, including dependent rows
-/

@[expose] public section

noncomputable section
namespace OrderedPhases.Defect

open Finset Power

variable {p : ℕ} [hp : Fact p.Prime] {X D I N : Type}

def radius (p : ℕ) [Fact p.Prime] : ℝ := ‖meanSum p‖ / p

theorem radius_pos : 0 < radius p :=
  div_pos (norm_pos_iff.mpr mean_ne) (Nat.cast_pos.mpr hp.out.pos)

variable [Fintype X] [Fintype I] [Fintype N] [DecidableEq N]

theorem lower_uniform (f g : I → X → ZMod p) (τ : X → ZMod p)
    (L : I × ZMod p → X → D)
    (hs : ∀ x, τ x = ∑ i, f i x)
    (hf : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = f i x)
    (hg : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = g i x + a * τ x)
    (μ : Law (N → X)) :
    radius p ≤ value (jointReadouts L) μ (jointPhase (fun _ => phase τ)) := by
  choose C hC using fun b => carry_local (N := N) b f g τ L hs hf hg
  let Q : (N → X) → Circle := jointPhase (fun _ => phase τ)
  let F (b : ZMod p) := digitTest (C b)
  let R := jointReadouts (I := N) L
  let z (b : ZMod p) := (root p : ℂ) ^ b.val * payoff R μ Q (F b)
  have he : ∑ b, z b = meanSum p := by
    simp only [z,payoff,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ x, (μ.mass x : ℂ) * meanSum p := by
        apply sum_congr rfl
        intro x _
        let S := ∑ i, (τ (x i)).val
        have hh : ∑ b : ZMod p, (root p : ℂ) ^ ((S : ZMod p) + b).val = meanSum p :=
          Equiv.sum_comp (Equiv.addLeft (S : ZMod p)) (fun b => (root p : ℂ)^b.val)
        rw [← hh,mul_sum]
        apply sum_congr rfl
        intro b _
        rw [← corrected τ L b (C b) x (hC b x)]
        dsimp only [F,Q,R]
        ring
      _ = _ := by rw [← sum_mul,← Complex.ofReal_sum,μ.total,Complex.ofReal_one,one_mul]
  rw [radius,div_le_iff₀ (Nat.cast_pos.mpr hp.out.pos),← he]
  have hz (b : ZMod p) : ‖z b‖ ≤ value R μ Q := by
    unfold z
    rw [norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
    exact test_le R μ Q _
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun b _ => hz b)).trans (by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]))

end OrderedPhases.Defect
