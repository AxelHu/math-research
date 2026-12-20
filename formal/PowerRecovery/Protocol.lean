import PowerRecovery.Moments

/-! A deterministic adaptive protocol. A measurement selects the
next procedure as an arbitrary function of an exact real answer. -/

noncomputable section
namespace PowerRecovery

universe u

inductive Protocol (d : ℝ) (β : Type u) : ℕ → Type u where
  | done (b : β) : Protocol d β 0
  | query {n : ℕ} (z : Set.Icc (0 : ℝ) d) (next : ℝ → Protocol d β n) :
      Protocol d β (n+1)

namespace Protocol

variable {d : ℝ} {β : Type u}

def output {n : ℕ} (P : Protocol d β n) (f : ℝ → ℝ) : β :=
  match P with
  | .done b => b
  | .query z next => (next (moment z f)).output f

def path {n : ℕ} (P : Protocol d β n) (f : ℝ → ℝ) :
    Fin n → Set.Icc (0 : ℝ) d :=
  match P with
  | .done _ => Fin.elim0
  | .query z next => Fin.cons z ((next (moment z f)).path f)

theorem same {n : ℕ} (P : Protocol d β n) (f g : ℝ → ℝ)
    (h : ∀ i, moment (P.path f i) f = moment (P.path f i) g) :
    P.output f = P.output g := by
  induction P with
  | done b => rfl
  | query z next ih =>
    have e : moment z f = moment z g := by
      simpa only [path, Fin.cons_zero] using h 0
    rw [output, output, ← e]
    apply ih
    intro i
    simpa only [path, Fin.cons_succ] using h i.succ

end Protocol
end PowerRecovery
