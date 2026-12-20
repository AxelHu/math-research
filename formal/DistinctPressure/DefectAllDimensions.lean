import DistinctPressure.DefectDimension
import DistinctPressure.PressureGrid

/-! All four exponents on the real attractor. Lower and upper box
dimensions use the critical covering exponents in PressureBox.
Packing dimension uses the countable-cover formulation there. -/

noncomputable section
namespace DistinctPressure.Defect
open Pressure Pressure.Interval Pressure.Covers
open scoped ENNReal

variable {σ ι : Type*} [Fintype σ] [Nonempty σ]
  (G : Generators σ) (K : Set unitInterval)

/-- The integer-scale pressure covers and the one-dimensional grid
both apply to the same set in the real line. -/
theorem upper_box_at_most
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (hne : K.Nonempty) {s : ℝ} (hs : 0 ≤ s) (hz : ZeroPressure G s) :
    upperBox ((Subtype.val : unitInterval → ℝ) '' K) ≤ ENNReal.ofReal (min 1 s) := by
  have hi : (Subtype.val : unitInterval → ℝ) '' K ⊆ unitInterval := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min (upper_le_one hi) ?_
  have he : upperBox ((Subtype.val : unitInterval → ℝ) '' K) = upperBox K := by
    have hcoe : Isometry (Subtype.val : unitInterval → ℝ) := isometry_subtype_coe
    simp only [upperBox, Uniform, Cost, hcoe.coveringNumber_image]
  rw [he]
  exact upper_le_root K (G.realizes hinv) hne hs ((zeroPressure_iff G hs).mp hz)

theorem all_dimensions_of_packet_inputs [Nonempty ι] {pack : ι → Packet}
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (hne : K.Nonempty) {s : ℝ} (hs : 0 ≤ s) (hz : ZeroPressure G s)
    (htest : PacketInputs G K pack) :
    let A := (Subtype.val : unitInterval → ℝ) '' K
    let d := ENNReal.ofReal (min 1 s)
    dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d := by
  let A := (Subtype.val : unitInterval → ℝ) '' K
  have hd := dimension_of_packet_inputs G K hinv hs hz htest
  have hu := upper_box_at_most G K hinv hne hs hz
  have hl := hd.ge.trans (dimH_le_lower A)
  exact ⟨hd, le_antisymm ((packing_le_upper A).trans hu) (hd.ge.trans (dimH_le_packing A)),
    le_antisymm ((lower_le_upper A).trans hu) hl,
    le_antisymm hu (hl.trans (lower_le_upper A))⟩

end DistinctPressure.Defect
