import MinimumSequence
import ZeroOrbit
import NoAnnulus

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

open Irreducible

variable {S I V : Type*} [Fintype I] {P : Chain S I} {g : S → I → ℝ} {a : ℝ}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Positive variance of a centered norm cocycle, from elementary geometry and
    two summable Poisson series. This also allows nonconstant transition
    probabilities uniformly positive for each letter. -/
theorem positive_irreducible (base : S)
    (hp : ∀ i, ∃ p : ℝ, 0 < p ∧ ∀ s, p ≤ P.p s i)
    (h₁ : P.Decays (P.drift g)) (h₂ : P.Decays (fun s => P.second g s - a))
    (T : I → V →ₗ[ℝ] V) (u : S → V) (norm : ∀ s, ‖u s‖ = 1)
    (action : ∀ s i, T i (u s) = Real.exp (g s i) • u (P.move s i))
    (dim : 1 < Module.finrank ℝ V) (hs : Strong T) (pr : RankOneLimit T) :
    0 < a := by
  by_contra! ha
  obtain ⟨H,pos,dom,small⟩ := minimum_sequence base h₂ ha
  let ψ := P.poisson (P.drift g)
  let v (s : S) := Real.exp (-ψ s) • u s
  obtain ⟨D,_,bψ⟩ := h₁.bound
  have b (s : S) : Real.exp (-D) ≤ ‖v s‖ ∧ ‖v s‖ ≤ Real.exp D := by
    unfold v
    rw [norm_smul, norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp (bψ s)).2),
      Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp (bψ s)).1)⟩
  have cocycle (s : S) (i : I) :
      T i (v s) = Real.exp (P.corrected g s i) • v (P.move s i) := by
    unfold v corrected increment ψ
    rw [map_smul, action, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨X,h,inv⟩ := annulus_of_minimizers T P.move H v (P.corrected g)
      (Real.exp_pos _) b cocycle small (fun i _ hu => by
        obtain ⟨_,hi,lo⟩ := hp i
        exact edge_tendsto pos dom i hi lo hu)
  exact no_annulus dim hs pr h inv

end Chain
end FlagRecovery.Barrier
