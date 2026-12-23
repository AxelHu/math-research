import CutOverlaps.PacketGainListCoordinates

/-! Geometric hypotheses for a localized coarse cell. Only pairs
above the last possible split threshold need zero avoidance. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)

variable {I : Type*} [Fintype I] {U : Set I} {lo hi : ℕ}

structure Products (f : A → ℝ → ℝ) (U : Set I) (C L ρ : ℝ) (lo hi N : ℕ) where
  maps : I → ℝ → ℝ
  spell : ∀ i, Spells f (maps i)
  norm : ℝ
  positive : 0 < norm
  slope : ∀ i ∈ U, ∀ y ∈ Line.segment, comparable C ‖deriv (maps i) y‖ norm
  narrow : spans (coordinate maps norm) U lo
  accuracy : (2*Fintype.card I)*C*ρ ≤ norm*period hi*period N
  localized : ∀ i ∈ U, ∀ j ∈ U, mesh I hi ≤
    dist (coordinate maps norm i) (coordinate maps norm j) → Localized (maps j) (maps i) L

namespace Products
variable (q : Gate f label N V C) (p : Products f U C L ρ lo hi N)

include d in
theorem measurable (inside : ∀ y, tail y ∈ Line.segment) (meas : Measurable tail)
    (i : I) (g : Γ) : Measurable (q.forecast tail (p.maps i) g) := by
  have agree := (p.spell i).compose (q.spell g)
  have cont : ContinuousOn (p.maps i ∘ q.act g) Line.segment :=
    fun _ hy => (agree.smooth d hy).continuousAt.continuousWithinAt
  have cont' := continuousOn_iff_continuous_restrict.mp cont
  have inTail : Measurable (fun y => (⟨tail y,inside y⟩ : Line.segment)) := meas.subtype_mk
  exact cont'.measurable.comp inTail

variable [Nonempty I]

include d in
theorem crossing (live : 0 < N) (first : V+N ≤ lo) (pc : 0 < C) (nn : 0 ≤ L)
    (rate : (2:ℝ)^L ≤ C)
    (low : lo ≤ k) (high : k < hi) (i : I) (yes : i ∈ U) (j : I) (ok : j ∈ U)
    (far : mesh I k < dist (coordinate p.maps p.norm i) (coordinate p.maps p.norm j))
    (near : dist (coordinate p.maps p.norm i) (coordinate p.maps p.norm j) ≤ tolerance k) :
    q.PairTest (p.maps j) (p.maps i) k (C^3*(2*Fintype.card I)) (C^3) L ρ := by
  have room := first.trans low
  have before : mesh I hi ≤ mesh I k :=
    div_le_div_of_nonneg_right (tolerance_anti (Nat.cast_le.mpr (by omega)))
      (Nat.cast_nonneg _)
  have localize := p.localized i yes j ok (before.trans far.le)
  refine ⟨p.spell i,room,live,by positivity,by positivity,?_,?_⟩
  · intro g y hy
    have gate := q.spell g
    have inside := gate.forward d hy
    have card : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    refine band_of_product d (p.spell i) gate hy pc (by positivity)
      (period_pos _).le dist_nonneg (period_pos _).le p.positive.le (p.slope i yes _ inside)
      (q.scale g y hy) (localize.bounds inside p.positive nn rate) ?_ ?_ ?_
    · rw [q.size_eq room]
      exact mesh_lower far
    · rw [q.size_eq room]
      exact near
    rw [q.size_eq room]
    exact p.accuracy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tolerance_anti (Nat.cast_le.mpr high.le)) p.positive.le)
      (period_pos _).le)
  intro g h same y hy
  exact (localize.stable _ ((q.spell g).forward d hy) _ ((q.spell h).forward d hy)).trans
    (mul_le_mul_of_nonneg_left (q.near g h same y hy) nn)

end Products
end DistinctPressure.PacketGain.Probe
