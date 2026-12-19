import MovingExceptions.PinAnchors
import MovingExceptions.RankBudget

/-! The rank obstruction part of the individual estimate for pins. -/
noncomputable section
namespace MovingExceptions.Pins
open Module Set Filter Topology MeasureTheory
open scoped ENNReal
variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem individual_pins {u v k : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hu : u < k) (he : (u : ℝ) + a ≤ k)
    (S : Set (X × (Fin (k-u) → E)))
    (f : Fin (k-u) → Y × E → ℝ) (A : Type*)
    (h : ∀ x ∈ S, ∀ i, AnchorData (f i) (v-u+1) A (x.1,x.2 i)
      (Filter.map (selectPin i) (𝓝[S] x))) :
    dimH S ≤ ↑(finrank ℝ (X × (Fin (k-u) → E)) -
      missing a * (v + missing a - k + 1)) := by
  have hh := dimH_anchors S f A (v-u+1) h
  rw [Fintype.card_fin] at hh
  exact hh.trans (Nat.cast_le.mpr (Nat.sub_le_sub_left (pin_budget ha hu he) _))

end MovingExceptions.Pins
