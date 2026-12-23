import CutOverlaps.HistorySetsBlock

/-! The pressure has a unique nonnegative root. Positive pressure
gives arbitrarily large total derivative weight before selection. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

namespace Block

theorem zero_iff (h : Block F K m) (c : Core F K) (hs : 0 ≤ s) :
    h.S.pressure s = 0 ↔ pressure K F s = 0 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.positive
  rw [h.pressure_eq c hs,mul_eq_zero,or_iff_right hm.ne']

end Block

namespace Core
variable (c : Core F K)
include c

theorem root : ∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0 := by
  obtain ⟨_,⟨h⟩⟩ := c.blocks.exists
  obtain ⟨s,⟨nn,hz⟩,uniq⟩ := h.S.pressure_root
  refine ⟨s,⟨nn,(h.zero_iff c nn).mp hz⟩,?_⟩
  rintro t ⟨nt,zero⟩
  exact uniq t ⟨nt,(h.zero_iff c nt).mpr zero⟩

theorem strict : StrictAntiOn (pressure K F) (Set.Ici 0) := by
  obtain ⟨m,⟨h⟩⟩ := c.blocks.exists
  intro s hs t ht lt
  have comp := h.S.pressure_strict hs ht lt
  rw [h.pressure_eq c hs,h.pressure_eq c ht] at comp
  exact lt_of_mul_lt_mul_left comp (Nat.cast_nonneg m)

theorem positive_below (hs : 0 ≤ s) (lt : s < t) (root : pressure K F t = 0) :
    0 < pressure K F s := by
  simpa only [root] using c.strict hs (hs.trans lt.le) lt

theorem growing (hs : 0 ≤ s) (pos : 0 < pressure K F s) :
    Tendsto (fun n => DistinctPressure.Pressure.bits (Z K F s n)) atTop atTop := by
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop pos
  exact tendsto_atTop_mono' atTop
    ((eventually_gt_atTop 0).mono fun _ hn => c.level_gain hs hn) large

end Core

end CutOverlaps.History.Sets
