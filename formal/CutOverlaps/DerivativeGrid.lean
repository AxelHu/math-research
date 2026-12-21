import CutOverlaps.TilePacking

/-! Actual dyadic cells for a vector of derivative coordinates.
The comparison of any two word cells is measurable in the tail. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Angles
open Phase

variable {X I Y : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

def grid (L : ℕ) (f : X → I → ℝ) : Cells X :=
  Cells.byLabel (fun x i => digit L 0 (f x i)) (fun _ => (Set.toFinite _).measurableSet)
    (Set.finite_range _)

theorem grid_tile (L : ℕ) (f : X → I → ℝ) (x : X) :
    (grid L f).atPoint x = tile f L x := rfl

variable [Fintype I]

theorem grid_size {L C : ℕ} {f : X → I → ℝ}
    (bound : ∀ x i, |f x i| ≤ C*period L) : (grid L f).parts.card ≤ boxes I C := by
  obtain ⟨U,cost,cover⟩ := tile_cover f (fun _ => 0) L C
  refine (Finset.card_le_card ?_).trans cost
  intro V hV
  obtain ⟨x,rfl⟩ := (grid L f).finite.mem_toFinset.mp hV
  rw [grid_tile]
  exact cover x (by simpa using bound x)

theorem grid_compare (L : ℕ) {f : Y → X → I → ℝ} (meas : ∀ x i, Measurable (fun y => f y x i))
    (x z : X) : MeasurableSet {y | z ∈ (grid L (f y)).atPoint x} := by
  have known (x : X) : Measurable (fun y i => digit L 0 (f y x i)) := by
    refine measurable_pi_lambda _ fun i => ?_
    exact (((meas x i).add_const 0).div_const (period L)).floor
  exact measurableSet_eq_fun (known z) (known x)

end CutOverlaps.Angles
