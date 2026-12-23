import CutOverlaps.PacketGainStageBlocks

/-! The public data of S = H G consist of the exterior record and
the finite gate index. Continuations may have overlapping supports
across different gate indices. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


theorem Piece.cancel (u : Piece G) : Function.Injective u.act := by
  intro x y h
  have low := raw_charge (G := G) u.value.property x y
  change dist x y ≤ _ * dist (u.act x) (u.act y) at low
  rw [h,dist_self,mul_zero] at low
  exact dist_eq_zero.mp (le_antisymm low dist_nonneg)

namespace Stage
variable {C Y Γ X : Type} (H : Y → Piece G) (J : Γ → Piece G) (idx : Γ → X)

def middle (z : C × Y × Γ) : Piece G := (H z.2.1).join (J z.2.2)

def exposed (z : C × Y × Γ) : C × X := (z.1,idx z.2.2)

theorem disjoint
    (head : ∀ y y', ∀ t t', (H y).act t = (H y').act t' → y = y')
    (gate : DisjointClass J idx) :
    DisjointClass (middle (C := C) H J) (exposed idx) := by
  rintro ⟨c,y,g⟩ ⟨c',y',g'⟩ eq t t' same
  change (c,idx g) = (c',idx g') at eq
  obtain ⟨rfl,classes⟩ := Prod.mk.inj eq
  change (H y).act ((J g).act t) = (H y').act ((J g').act t') at same
  obtain rfl := head _ _ _ _ same
  obtain rfl := gate _ _ classes _ _ ((H y).cancel same)
  rfl

variable [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
    [Fintype Γ] [Nonempty Γ] [Fintype X] [Nonempty X]

theorem public_count {τ : ℝ}
    (small : count C ≤ τ*n/8) (fixed : count X ≤ τ*n/8) :
    count (C × X) ≤ τ*n/4 := by
  rw [count_prod]
  linarith only [small,fixed]

theorem total_count {c h g : ℝ}
    (clock : count C ≤ c*n) (head : count Y ≤ h*n) (gate : count Γ ≤ g*n) :
    count (C × Y × Γ) ≤ (c+h+g)*n := by
  rw [count_prod,count_prod]
  linarith only [clock,head,gate]

end Stage
end DistinctPressure.PacketGain
