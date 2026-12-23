import CutOverlaps.PacketGainBaseFrame
import CutOverlaps.ClockPacketTests

/-! A geometric one-packet report for the exact clock interface.
The coarse resolution is selected independently of the requested
accuracy. One extra bit in both refined labels suffices. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

def front (G : Generators σ) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (d : Scale.Support G.family.system k) (n c : ℕ) : Scale.Support G.family.system n →
      Scale.Support G.family.system n :=
  letI := targetMetric G analytic d n
  coarse ((G.family.system.letters.card:ℝ)^n) n c

def threeLabel (G : Generators σ) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (o q : Source K) (d : Scale.Support G.family.system k)
    (u : q.A → Scale.Support G.family.system n) (π : q.A → Word o.A m)
    (g : q.A → B) (c : ℕ) :=
  tripleLabel (front G analytic d n c ∘ u) g (oldTag o d.val n c ∘ π)

theorem two_errors {l t : ℕ} (room : t+1 ≤ l) :
    period l + period l ≤ period t := by
  have bound : period l ≤ period (t+1) := tolerance_anti (Nat.cast_le.mpr room)
  refine (add_le_add bound bound).trans_eq ?_
  rw [Angles.period_add,show period 1 = 1/2 by simpa [period] using tolerance_nat 1]
  ring

variable {o q : Source K} {d : Scale.Support G.family.system k}
    {u : q.A → Scale.Support G.family.system n} {π : q.A → Word o.A m} {g : q.A → B}
    (frame : Frame G o q d u π g) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

include frame analytic in
theorem Frame.accurate {t : ℕ} (room : t+1 ≤ c*n) :
    Defines q (threeLabel G analytic o q d u π g c) t := by
  letI := targetMetric G analytic d n
  intro x y same z hz
  obtain ⟨first,rest⟩ := Prod.mk.inj same
  obtain ⟨marks,old⟩ := Prod.mk.inj rest
  have pos : 0 < (G.family.system.letters.card:ℝ)^n :=
    pow_pos (Nat.cast_pos.mpr G.family.system.nonempty.card_pos) _
  have target : dist (u x) (u y) ≤ period (c*n) :=
    coarse_diameter (n := n) (c := c) (x := u x) (y := u y) pos
      (Scale.support_card G.family.system n) first
  have older := old_close o d.val (v := π x) (w := π y) (n := n) (c := c) old ⟨z,hz⟩
  exact (frame.close analytic marks ⟨z,hz⟩).trans
    ((add_le_add target older).trans (two_errors room))

include frame analytic in
theorem Frame.lowCost {t : ℕ} {δ : ℝ} {w : LipEnd unitInterval → ℝ}
    (law : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law G.family.system n w x)
    (mp : MeasurePreserving π q.ν (Angles.marginal (Line.bernoulli o.ν) m))
    (le : c ≤ a) (room : t+1 ≤ a*n)
    (bill : combined o G.family.system w (front G analytic d n a) (oldTag o d.val (m := m) n a) -
      combined o G.family.system w (front G analytic d n c) (oldTag o d.val (m := m) n c) ≤ δ) :
    Clock.LowCost q (threeLabel G analytic o q d u π g c) t δ := by
  letI := targetMetric G analytic d n
  have pos : 0 < (G.family.system.letters.card:ℝ)^n :=
    pow_pos (Nat.cast_pos.mpr G.family.system.nonempty.card_pos) _
  exact forward o q u π g law mp
    (fun _ _ h => coarse_nested pos le h)
    (fun _ _ h => old_nested o d.val le h)
    (frame.accurate analytic room) bill

end DistinctPressure.PacketGain
