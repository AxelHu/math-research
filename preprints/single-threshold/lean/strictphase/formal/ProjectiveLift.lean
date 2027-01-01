import VarianceClock

noncomputable section
namespace FlagRecovery.Barrier
open Finset

variable {S I : Type*} [Fintype I]

/-- Accumulate log-volume increments over the same letter process.
    Neither the state nor the probabilities depend on the height. -/
def Chain.lift (P : Chain S I) (g : S → I → ℝ) : Chain (S × ℝ) I where
  move := fun s i => (P.move s.1 i, s.2 + g s.1 i)
  p := fun s => P.p s.1
  total := fun s => P.total s.1
  nonneg := fun s => P.nonneg s.1

namespace Chain

def increment (P : Chain S I) (g : S → I → ℝ) (ψ : S → ℝ) (s : S) (i : I) :=
  g s i + ψ (P.move s i) - ψ s

def raised (ψ : S → ℝ) (p : S × ℝ) := p.2 + ψ p.1

variable (P : Chain S I) (g : S → I → ℝ) (ψ : S → ℝ)

theorem jump_eq (s : S × ℝ) (i : I) :
    raised ψ ((P.lift g).move s i) - raised ψ s = P.increment g ψ s.1 i := by
  simp only [raised, lift, increment]
  ring

theorem lift_walk {D J : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hψ : ∀ s, |ψ s| ≤ D)
    (center : ∀ s, ∑ i, P.p s i * P.increment g ψ s i = 0)
    (bound : ∀ s i, |P.increment g ψ s i| ≤ J) :
    Walk (P.lift g) Prod.snd (raised ψ) D J where
  D0 := hD
  J0 := hJ
  correct := fun s => by simpa only [raised, add_sub_cancel_left] using hψ s.1
  centred := by
    intro s
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, P.p s.1 i * (raised ψ ((P.lift g).move s i) - raised ψ s) := by
        rw [show (∑ i, P.p s.1 i * (raised ψ ((P.lift g).move s i) - raised ψ s)) =
          (P.lift g).step (fun t => raised ψ t - raised ψ s) s from rfl,
          step_sub, step_const]
      _ = _ := by simp only [P.jump_eq, center]
  jump := by
    intro s i
    rw [P.jump_eq]
    exact bound _ _

theorem lift_variance {q : S → ℝ} {a D J L : ℝ}
    (w : Walk (P.lift g) Prod.snd (raised ψ) D J)
    (clock : ∀ s, ∑ i, P.p s i * (P.increment g ψ s i)^2 =
      a * (1 + q s - P.step q s))
    (ha : 0 < a) (bq : ∀ s, |q s| ≤ L) :
    ∃ b : ℕ, ∀ s, a ≤ (P.lift g).atTime
        (fun t => (raised ψ t - raised ψ s)^2) b s := by
  refine w.variance_block (q := fun s => q s.1) ?_ ha (fun s => bq s.1)
  intro s
  rw [step]
  simp only [P.jump_eq]
  exact clock s.1

end Chain
end FlagRecovery.Barrier
