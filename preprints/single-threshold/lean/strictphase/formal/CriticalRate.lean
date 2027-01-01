import CouplingPoisson
import BarrierPotential
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open Filter Topology
namespace Chain

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {d : S → S → ℝ} {e : ℕ → ℝ} (h : P.Coupling d e)

/-- The criticality test uses the average logarithmic loss of complete words.
    It can equivalently be taken at just one initial state. -/
def driftRate (P : Chain S I) (g : S → I → ℝ) (s : S) (n : ℕ) :=
  (n : ℝ)⁻¹ * (P.lift g).atTime Prod.snd n (s,0)

theorem mean_lift (P : Chain S I) (g : S → I → ℝ) (n : ℕ) (s : S) (y : ℝ) :
    (P.lift g).atTime Prod.snd n (s,y) = y + P.pot (P.drift g) n s := by
  induction n generalizing s y with
  | zero => simp [time_zero, pot]
  | succ n ih =>
    have eq : (P.lift g).atTime Prod.snd n = fun t =>
        t.2 + P.pot (P.drift g) n t.1 := by
      funext t
      exact ih _ _
    rw [time_succ, eq, step_add]
    have h1 : (P.lift g).step Prod.snd (s,y) = y + P.drift g s := by
      simp only [step, lift, drift, mul_add, sum_add_distrib, ← sum_mul,
        P.total, one_mul]
    have h2 : (P.lift g).step (fun t => P.pot (P.drift g) n t.1) (s,y) =
        P.pot (P.drift g) (n+1) s - P.drift g s := by
      have hd := P.pot_diff (P.drift g) n s
      change P.step (P.pot (P.drift g) n) s = _
      unfold pot at *
      rw [sum_range_succ]
      linarith
    rw [h1, h2]
    ring

include h

theorem Coupling.critical {g : S → I → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (lip : ∀ x y i, |g x i - g y i| ≤ C*d x y) {s : S}
    (zero : Tendsto (P.driftRate g s) atTop (𝓝 0)) :
    P.Decays (P.drift g) := by
  obtain ⟨m,hm,hb⟩ := h.limit hC (h.lip_drift lip) s
  have limit : Tendsto (P.driftRate g s) atTop (𝓝 m) := by
    unfold driftRate
    simp only [P.mean_lift, zero_add, pot]
    exact hm.cesaro
  have he := tendsto_nhds_unique limit zero
  simpa only [he, sub_zero] using hb

end Chain
end FlagRecovery.Barrier
