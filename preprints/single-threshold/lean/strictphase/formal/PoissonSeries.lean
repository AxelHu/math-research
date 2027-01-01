import BarrierKernel

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- Uniform summability of the iterates of a centred observable. -/
def Decays (f : S → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Summable e ∧ ∀ n s, |P.atTime f n s| ≤ e n

def poisson (f : S → ℝ) (s : S) : ℝ :=
  ∑' n, P.atTime f n s

variable {P}

theorem Decays.summable {f : S → ℝ} (h : P.Decays f) (s : S) :
    Summable (fun n => P.atTime f n s) := by
  obtain ⟨e,he,hb⟩ := h
  apply Summable.of_norm_bounded he
  exact fun i => by rw [Real.norm_eq_abs]; exact hb i s

theorem Decays.bound {f : S → ℝ} (h : P.Decays f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |P.poisson f s| ≤ C := by
  obtain ⟨e,he,hb⟩ := h
  refine ⟨|∑' n, e n|, abs_nonneg _, fun s => ?_⟩
  have h₁ (i : ℕ) : ‖P.atTime f i s‖ ≤ e i := by rw [Real.norm_eq_abs]; exact hb i s
  have h₂ : Summable (fun i => ‖P.atTime f i s‖) :=
    Summable.of_norm_bounded he (fun i => by rw [norm_norm]; exact h₁ i)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm h₂).trans
    ((h₂.tsum_le_tsum h₁ he).trans (le_abs_self _))

theorem Decays.equation {f : S → ℝ} (h : P.Decays f) (s : S) :
    P.poisson f s = f s + P.step (P.poisson f) s := by
  have tail : HasSum (fun k => P.atTime f (k+1) s) (P.step (P.poisson f) s) := by
    simp only [time_succ, step]
    apply hasSum_sum (f := fun i k => P.p s i * P.atTime f k (P.move s i))
    exact fun i _ => (h.summable (P.move s i)).hasSum.mul_left _
  exact (h.summable s).tsum_eq_zero_add.trans (congrArg (f s + ·) tail.tsum_eq)

theorem decays_of_geometric {f : S → ℝ} {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n s, |P.atTime f n s| ≤ C * r^n) : P.Decays f :=
  ⟨_, (summable_geometric_of_lt_one hr hr').mul_left C, h⟩

end Chain
end FlagRecovery.Barrier
