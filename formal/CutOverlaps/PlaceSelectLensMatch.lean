import CutOverlaps.PlaceSelectLensCross

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y X : Type*} {tail : Y → ℂ} {J P G H : List A}
    {C L W M u δ ρ : ℝ} {N b k T lo hi : ℕ}

local notation "run" => RealMultipliers.word φ

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    [MeasurableSpace Γ] {label : Cells Γ} (q : Gate φ I label N T C)


namespace Crossing

variable {q} (p : Crossing q J P k W M L ρ)

include p in
omit [Fintype A] in
theorem short : period N ≤ 1/2 := by
  have h : period 1 = 1/2 := by simp only [period,tolerance_nat,pow_one]
  exact (TestGeometry.mesh_mono p.positive).trans_eq h

include d p

theorem location {y z : Y} (hy : tail y ∈ I) (hz : tail z ∈ I) (g : Γ)
    (hit : dist (q.forecast tail J g y) (q.forecast tail P g z) < ρ) :
    dist (tail z) (tail y) ≤ footprint d.data.maximum M * q.size k g :=
  ((p.bands g _ hy).location d hy hz (period_pos _) p.short p.lower hit).2

theorem match_tag (pc : 0 ≤ C) (inside : ∀ y, tail y ∈ I) {g h : Γ}
    (same : h ∈ label.atPoint g) {y z w : Y}
    (first : dist (q.forecast tail J g y) (q.forecast tail P g z) < ρ)
    (second : dist (q.forecast tail J h y) (q.forecast tail P h w) < ρ)
    (tag : stamp tail N k (q.level g) z = stamp tail N k (q.level h) w)
    (side_eq : side (q.read tail y g) = side (q.read tail y h)) (b : Bool) :
    |coordinates D (q.read tail y g) b - coordinates D (q.read tail y h) b| ≤
      4*C*distanceFee d.data.maximum d.data.loss M C L W * period N := by
  obtain ⟨level,sq⟩ := Prod.mk.inj tag
  rw [← level] at sq
  have size : q.size k h = q.size k g := by rw [Gate.size,Gate.size,level]
  have band := p.bands h (tail y) (inside y)
  rw [size] at band
  have inputs : dist (tail z) (tail w) ≤ 2*q.size k g * period N := by
    rw [Gate.size,mul_assoc,← period_sum]
    exact square_close sq
  have left := q.scale g _ (inside y)
  have right := q.scale h _ (inside y)
  rw [←level] at right
  have near := q.near g h same _ (inside y)
  have gap := p.localize.close _ (d.stays (q.word g) (inside y)) _ (d.stays (q.word h) (inside y))
  refine chart pc (period_pos _) left.2 right.2 ?_ side_eq b
  exact distance_derivative d (inside y) (inside z) (inside w) (period_pos _) (q.size_le p.room g)
    p.short p.lower p.upper p.regular (p.bands g _ (inside y)) band first second inputs
    left.1 right.1 near (gap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left near p.regular) (norm_nonneg _)))

end Crossing
end Lens

end CutOverlaps.History.Sets
