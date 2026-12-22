import CutOverlaps.PairRemainder

/-! The interval pair of words. The conjugating coordinate is
only an auxiliary device. Both words and all estimates in the
conclusion concern the original generators. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open TestGeometry

namespace Swap

theorem perturb {a b u v lo hi t : ℝ}
    (main : lo * t ≤ dist a b ∧ dist a b ≤ hi * t)
    (small : dist u v ≤ lo / 2 * t) :
    lo / 2 * t ≤ dist (a + u) (b + v) ∧
      dist (a + u) (b + v) ≤ (hi + lo / 2) * t := by
  have lower := sub_distance (a + u) u (b + v) v
  rw [add_sub_cancel_right,add_sub_cancel_right] at lower
  constructor
  · linarith only [lower,main.1,small]
  rw [add_mul]
  exact (add_distance _ _ _ _).trans (add_le_add main.2 small)

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ}
    {i : A} {c : ℝ}

theorem construct (s : Interval f) (d : Distortion.Data f segment)
    (hc : c ∈ segment) (fixed : f i c = c) (q : Linearizer (f i) c)
    (j : A) (varies : ¬ ∀ x ∈ segment, twist q.h (f j) x = twist q.h (f j) c)
    (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x) : Nonempty (SwapPair f) := by
  have ne : i ≠ j := by
    intro same
    subst j
    apply varies
    intro x hx
    rw [linearized q (letter s i) (s.forward i) hc hx,linearized q (letter s i) (s.forward i) hc hc]
  have smooth := twist_analytic (coordinate q) (letter s j) (s.forward j)
  obtain ⟨b,t,live⟩ := localize s d hc fixed moves smooth varies
  obtain ⟨lo,hi,pl,ph,bounds⟩ := live.bounds
  obtain ⟨n,rem⟩ := small_remainder d (coordinate q) (half_pos pl)
  refine ⟨⟨n,b,fun _ => i,t,i,j,ne,lo/2,hi+lo/2,half_pos pl,add_pos ph (half_pos pl),?_⟩⟩
  intro m w x y hx hy
  dsimp only
  rw [expansion s q hc j t n w hx,expansion s q hc j t n w hy]
  exact perturb (bounds x hx y hy) (rem i j t w x hx y hy)

end Swap

variable {A : Type*} [Nonempty A] [Fintype A] {f : A → ℝ → ℝ}

/-- Under the raw interval assumptions, if no common chart exists,
a single exchange of two letters yields an everywhere bi-Lipschitz
difference of log derivatives, uniformly over all outer products. -/
theorem Interval.swap_pair (sys : Interval f)
    (moves : ¬ ∃ z ∈ segment, ∀ a, f a z = z)
    (nc : ¬ Nonempty (Chart f)) : Nonempty (SwapPair f) := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨c,hc,fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (sys.analytic i).continuousOn zero_le_one (sys.forward i)
  obtain ⟨q⟩ := sys.linearizer i hc fix.eq
  obtain ⟨j,varies⟩ := Swap.nonconstant sys q hc nc
  obtain ⟨d⟩ := sys.word_data
  exact Swap.construct sys d hc fix.eq q j varies moves

end CutOverlaps.Line
