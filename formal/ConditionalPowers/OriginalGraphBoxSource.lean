import ConditionalPowers.OriginalGraphSetPass
import ConditionalPowers.BoxProducts
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalGraphBoxSource
/-- Countable compact/box pieces bound BOTH the pin and the free configuration dimensions even though the union itself need not have box dimension t. Applies also to a subset of that union. -/
theorem powers {Y:Type*} [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (S:Set Y) (parts:ℕ→Set Y)
    (inc:S⊆⋃ i,parts i) {t:ℝ} (pos:0≤t) (cover:∀ i,BoxProducts.coversAtMost (parts i) ⟨t,pos⟩) (n:ℕ):
    dimH (BoxProducts.powerSet S n)≤ENNReal.ofReal ((n:ℝ)*t):=by
  have sub:BoxProducts.powerSet S n ⊆ BoxProducts.powerSet (⋃ i,parts i) n:=fun _ x i=>inc (x i)
  apply (dimH_mono sub).trans
  have h:=BoxProducts.dimH_power_countable parts ⟨t,pos⟩ cover n
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  rw [ENNReal.ofReal_natCast]
  let D : ℝ≥0 := ⟨t,pos⟩
  have et : t.toNNReal=D := Subtype.ext (Real.coe_toNNReal t pos)
  have eq : ENNReal.ofReal t=↑D := congrArg ENNReal.ofNNReal et
  rw [eq];exact h
#print axioms powers
end ConditionalPowers.OriginalGraphBoxSource
