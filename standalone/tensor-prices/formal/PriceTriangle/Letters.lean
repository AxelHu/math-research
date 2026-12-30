module
public import PriceTriangle.Exact
public import PriceTriangle.Alphabet

/-!
# Exact optimum using actual log alphabet sizes

For each cut count the increase in the logarithm of the cardinality
of the visible alphabet upon appending the auxiliary coordinates.
When one side knows at least two original letters, that side is
injective and has zero increment. Only the other side is counted here.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open MeasureTheory Module

namespace Projection

variable {Θ I K V : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  [Fintype I] [Field K] [AddCommGroup V] [Module K V]
  (A B C : Projection μ) (S : I → Projection μ) (a b : I → Dual K V)

/-- The logarithmic increment on the side seeing at most one original
letter. Inactive line families contribute zero. -/
def letterCost : ℝ := by
  classical
  let grow (M : (V × V) →ₗ[K] V) (E : Events I (Θ × ℝ) (μ.prod volume)) (x : Θ × ℝ) :=
    logSize (M.prod (mixed a b (active E.hit x))) - logSize M
  exact ∫ x, grow (LinearMap.fst K V V) (A.events B C S) x +
    grow (LinearMap.snd K V V) (B.events C A S) x +
    grow (sumLetter K V) (C.events A B S) x +
    grow 0 (A.exteriorEvents B C S) x ∂μ.prod volume

theorem letterCost_eq [FiniteDimensional K V] :
    A.letterCost B C S a b = A.cutPrice B C S a b * Real.log (Nat.card K : ℝ) := by
  classical
  have ha := (A.events B C S).integrable_rank K b
  have hb := (B.events C A S).integrable_rank K a
  have hc := (C.events A B S).integrable_rank K (a-b)
  have he := (A.exteriorEvents B C S).integrable_rank K (fun i => (a i,b i))
  unfold letterCost
  simp only [increment_a,increment_b,increment_c,increment_empty,← add_mul]
  rw [integral_mul_const,integral_add ((ha.fun_add hb).fun_add hc) he,
    integral_add (ha.fun_add hb) hc,integral_add ha hb]
  rfl

end Projection

namespace Euclidean

/-- Certificate costs specified with log cardinalities and unrestricted
geometric locations in the plane. -/
def letterCosts (A B C : ℂ) (p n r : ℕ) [Fact p.Prime] : Set ℝ :=
  let K := ZMod p
  let V := Fin n → Fin r → K × K
  { t | ∃ (I : Type) (_ : Fintype I) (a b : I → Dual K V) (g : I → K → Circle)
      (u v w : V → Circle) (S : I → ℂ),
      (∀ x y, productPhase (Fin n) (productPhase (Fin r)
        (elementary (ZMod.toCircle (N := p)))) x y = factors a b g u v w x y) ∧
      t = (vertex A).letterCost (vertex B) (vertex C) (vertex ∘ S) a b }

/-- The final formula, with the price expressed as the integral of the
change in log alphabet size. -/
theorem exact_letter_price {A B C : ℂ} (hn : area A B C ≠ 0) (p n r : ℕ) [Fact p.Prime] :
    IsLeast (letterCosts A B C p n r) ((n : ℝ) * r * kappa A B C * Real.log p) := by
  have he : letterCosts A B C p n r = costs A B C p n r := by
    unfold letterCosts costs
    simp only [Projection.letterCost_eq,Nat.card_zmod]
  rw [he]
  exact exact_price hn p n r

end Euclidean
end PhasePrices.Triangle
