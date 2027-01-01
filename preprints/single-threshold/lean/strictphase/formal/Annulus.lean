import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Annulus (X : Set V) : Prop where
  nonempty : X.Nonempty
  closed : IsClosed X
  bounds : ∃ l L : ℝ, 0 < l ∧ ∀ x ∈ X, l ≤ ‖x‖ ∧ ‖x‖ ≤ L

namespace Annulus

variable {X : Set V} (h : Annulus X)

include h

omit [NormedSpace ℝ V] in
theorem nonzero {x : V} (hx : x ∈ X) : x ≠ 0 := by
  obtain ⟨l,_,hl,b⟩ := h.bounds
  exact norm_pos_iff.mp (hl.trans_le (b _ hx).1)

/-- An eigenvector in the annulus can only have unimodular eigenvalue. -/
theorem unit {B : V →ₗ[ℝ] V} (hb : Set.MapsTo B X X) {y : V} (hy : y ∈ X)
    {c : ℝ} (hc : B y = c • y) : |c| = 1 := by
  obtain ⟨l,L,hl,b⟩ := h.bounds
  have hpos := hl.trans_le (b y hy).1
  have pow (n : ℕ) : (c^n) • y ∈ X := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      have a := hb ih
      rwa [map_smul, hc, smul_smul, ← pow_succ] at a
  have bounds (n : ℕ) : l ≤ |c|^n * ‖y‖ ∧ |c|^n * ‖y‖ ≤ L := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_pow] using b _ (pow n)
  rcases lt_trichotomy |c| 1 with lt|eq|gt
  · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hl hpos) lt
    exact False.elim ((bounds n).1.not_gt ((lt_div_iff₀ hpos).mp hn))
  · exact eq
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L / ‖y‖) gt
    exact False.elim ((bounds n).2.not_gt ((div_lt_iff₀ hpos).mp hn))

end Annulus

end Irreducible
end FlagRecovery.Barrier
