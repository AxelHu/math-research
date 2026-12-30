module

public import FourAnalysis.Image

@[expose] public section

/-!
# Absorbing local normalizations

A product of local circle corrections can be absorbed into the four
one-bounded tests before applying the inverse theorem.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]
  {A B R S : X →+ W} {q Q : X → ℂ} {a b r s : W → ℂ}
  {a' b' r' s' : W → ℂ} {ρ C : ℕ} [Fintype X] [Fintype W]

omit [Fintype W] in
lemma bias_absorb
    (hc : ∀ x, Q x = q x * (a' (A x) * (b' (B x) * (r' (R x) * s' (S x))))) :
    bias A B R S Q a b r s =
      bias A B R S q (a' * a) (b' * b) (r' * r) (s' * s) := by
  unfold bias
  congr 1
  refine expect_congr rfl (fun x _ => ?_)
  simp only [hc, Pi.mul_apply]
  ring

/-- The normalized game need not itself have a quadratic payoff. -/
theorem corrected_decay (inv : Inverse W C) (hC : 0 < C)
    (hAB : Coordinates A B) (hAR : Coordinates A R) (hAS : Coordinates A S)
    (hBR : Coordinates B R) (hBS : Coordinates B S) (hRS : Coordinates R S)
    (hq : Quadratic q)
    (rank : ∀ p t : W → ℂ, Quadratic p → Quadratic t → RankAtLeast hRS (twist A B q p t) ρ)
    (hc : ∀ x, Q x = q x * (a' (A x) * (b' (B x) * (r' (R x) * s' (S x)))))
    (ha' : Bounded a') (hb' : Bounded b') (hr' : Bounded r') (hs' : Bounded s')
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    bias A B R S Q a b r s ≤ (2 : ℝ) ^ (-(ρ : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  rw [bias_absorb hc]
  exact four_decay inv hC hAB hAR hAS hBR hBS hRS hq rank
    (ha'.mul ha) (hb'.mul hb) (hr'.mul hr) (hs'.mul hs)

end
end FourAnalysis
