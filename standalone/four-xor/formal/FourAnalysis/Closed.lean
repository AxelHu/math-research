module

public import FourInversion
import PFR.TorsionEndgame

@[expose] public section

/-!
# Genuine quadratic inversion and four-site decay

The proof imports the bounded-torsion endgame of the public PFR project.
The sole dependency on that development is the theorem torsion_PFR.
There is no assumed combinatorial, inverse or analytic inequality.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate


variable {m : ℕ}

theorem pfrInput {G : Type*} [AddCommGroup G]
    (hm : 2 ≤ m) (he : ∀ x : G, m • x = 0) : SetCover G m :=
  fun {_} hfin {_} hne hsmall => torsion_PFR hm he hfin hne hsmall

/-- An explicit positive integer cost depending only on the torsion parameter. -/
def genuineCost (m : ℕ) : ℕ := uniformCost m (coverCost m)

lemma genuineCost_pos (m : ℕ) : 0 < genuineCost m := uniformCost_pos _ _

/-- The exponent is polynomial in the torsion parameter, with a
factor given by the maximum prime valuation, bounded by log base 2. -/
theorem genuineCost_eq (m : ℕ) :
    genuineCost m = 808 * ((2597 + 442368 * m^3) * (2 * depth m + 1) + 1) := by
  unfold genuineCost uniformCost inverseCost residueCost layerCost cosetCost coverCost
  ring

theorem genuine_inverse {W : Type*} [AddCommGroup W] [Fintype W]
    (hm : 2 ≤ m) (he : ∀ x : W, m • x = 0) : Inverse W (genuineCost m) :=
  inverse_of_covering (SetCover.covering (pfrInput hm (space_exponent he))) (by omega) he

/-- Normalized witnesses take values in the roots of unity, with no
loss in the correlation threshold even for even torsion. -/
theorem genuine_roots {W : Type*} [AddCommGroup W] [Fintype W]
    (hm : 2 ≤ m) (he : ∀ x : W, m • x = 0)
    {f : W → ℂ} (hf : Bounded f) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hu : δ ^ 8 ≤ U3Power f) :
    ∃ q : W → ℂ, Quadratic q ∧ q 0 = 1 ∧
      (∀ x, q x ^ (2*m) = 1 ∧ (Odd m → q x ^ m = 1)) ∧
      δ ^ genuineCost m ≤ ‖𝔼 z, f z * conj (q z)‖ :=
  (genuine_inverse hm he).roots he hf hd hd' hu

/-- The uniform formulation includes the trivial exponent by using 2m. -/
theorem polynomial_inverse.{u} (hm : 0 < m) :
    ∃ C : ℕ, 0 < C ∧ ∀ (W : Type u) [AddCommGroup W] [Fintype W],
      (∀ x : W, m • x = 0) → Inverse W C := by
  refine ⟨genuineCost (2*m), genuineCost_pos _, ?_⟩
  intro W _ _ he
  exact genuine_inverse (by omega) (fun x => by rw [mul_smul, he, smul_zero])

/-- Exponential decay from algebraic rank, with no inverse hypothesis. -/
theorem genuine_decay {X W : Type*} [AddCommGroup X] [AddCommGroup W]
    [Fintype X] [Fintype W] {A B R S : X →+ W} {q : X → ℂ}
    {a b r s : W → ℂ} {ρ : ℕ}
    (hm : 2 ≤ m) (he : ∀ w : W, m • w = 0)
    (hAB : Coordinates A B) (hAR : Coordinates A R) (hAS : Coordinates A S)
    (hBR : Coordinates B R) (hBS : Coordinates B S) (hRS : Coordinates R S)
    (hq : Quadratic q)
    (rank : ∀ p t : W → ℂ, Quadratic p → Quadratic t → RankAtLeast hRS (twist A B q p t) ρ)
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    bias A B R S q a b r s ≤
      (2 : ℝ) ^ (-(ρ : ℝ) / (8 * (genuineCost m : ℝ) ^ 2)) :=
  four_decay (genuine_inverse hm he) (genuineCost_pos _) hAB hAR hAS hBR hBS hRS
    hq rank ha hb hr hs

end
end FourAnalysis.Inversion
