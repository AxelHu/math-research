module

public import FourAnalysis.Inversion
public import FourAnalysis.BSG
public import FourAnalysis.Corrected

@[expose] public section

/-!
# Quantitative inversion from a single Marton covering input

The supplied hypothesis is restricted to finite abelian groups of the
specified exponent. It is exactly the covering conclusion, with no
additional iterated-sumset containment or lower bound on subgroup size.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical Pointwise

/-- The only external input, in the standard large-doubling-parameter
normalization. The exponent c may be rounded up to a natural number. -/
def Covering (Y : Type*) [AddCommGroup Y] (c : ℕ) : Prop :=
  ∀ (B : Finset Y) (K : ℝ), B.Nonempty → 1 ≤ K →
    ((B+B).card : ℝ) ≤ K * B.card →
    ∃ (H : AddSubgroup Y) (U : Finset Y), Nat.card H ≤ B.card ∧
      (U.card : ℝ) ≤ (2*K)^c ∧ ∀ y ∈ B, ∃ u ∈ U, y-u ∈ H

variable {Y : Type*} [AddCommGroup Y] {c m : ℕ}

lemma Covering.normalize (hc : Covering Y c) : Marton Y (2*c) := by
  intro B ε hn he he' hd
  have hk : 1 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have hd' : ((B+B).card : ℝ) ≤ 1/ε * B.card := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hd
  obtain ⟨H,U,hH,hU,hu⟩ := hc B (1/ε) hn hk hd'
  refine ⟨H,U,hH,?_,hu⟩
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ (ε ^ 2) ^ c)).trans ?_
  rw [← mul_pow]
  refine pow_le_one₀ (by positivity) ?_
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_iff₀ he]
  nlinarith

def uniformCost (m c : ℕ) : ℕ := inverseCost m 72 (2*c)

lemma uniformCost_pos (m c : ℕ) : 0 < uniformCost m c := inverseCost_pos _ _ _

theorem inverse_of_covering {W : Type*} [AddCommGroup W] [Fintype W]
    (hc : Covering (Space W) c) (hm : 0 < m) (he : ∀ w : W, m • w = 0) :
    Inverse W (uniformCost m c) :=
  inverse_of_graph_inputs (polynomial_bsg _) hc.normalize (by decide) hm he

/-- Genuine quadratic inversion, uniformly in the finite group and
including the endpoint, conditional only on Marton covering. -/
theorem uniform_inverse.{u} (hm : 0 < m)
    (cover : ∀ (Y : Type u) [AddCommGroup Y] [Fintype Y],
      (∀ y : Y, m • y = 0) → Covering Y c) :
    ∃ C : ℕ, 0 < C ∧ ∀ (W : Type u) [AddCommGroup W] [Fintype W],
      (∀ x : W, m • x = 0) → Inverse W C := by
  refine ⟨uniformCost m c, uniformCost_pos _ _, ?_⟩
  intro W _ _ he
  exact inverse_of_covering (cover _ (space_exponent he)) hm he

/-- Direct bridge from the covering theorem and the algebraic rank
threshold to the four-site exponential estimate. -/
theorem decay_of_covering {X W : Type*} [AddCommGroup X] [AddCommGroup W]
    [Fintype X] [Fintype W] {A B R S : X →+ W} {q : X → ℂ}
    {a b r s : W → ℂ} {ρ : ℕ}
    (hc : Covering (Space W) c) (hm : 0 < m) (he : ∀ w : W, m • w = 0)
    (hAB : Coordinates A B) (hAR : Coordinates A R) (hAS : Coordinates A S)
    (hBR : Coordinates B R) (hBS : Coordinates B S) (hRS : Coordinates R S)
    (hq : Quadratic q)
    (rank : ∀ p t : W → ℂ, Quadratic p → Quadratic t → RankAtLeast hRS (twist A B q p t) ρ)
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    bias A B R S q a b r s ≤
      (2 : ℝ) ^ (-(ρ : ℝ) / (8 * (uniformCost m c : ℝ) ^ 2)) :=
  four_decay (inverse_of_covering hc hm he) (uniformCost_pos _ _) hAB hAR hAS hBR hBS hRS
    hq rank ha hb hr hs

end
end FourAnalysis.Inversion
