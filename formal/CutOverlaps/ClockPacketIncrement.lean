import CutOverlaps.ClockPacketBand

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {K : Set unitInterval} (q : Source K)

theorem fresh_grid (l v : ℕ) :
    entropy q.paths univ (Grid.moved (location q.model v) l) (words q.A l) = pointPrice q v := by
  have h := (fresh q.ν (ahead_location q.model v) l).zero
  change cmi q.paths _ _ (blank _) = 0 at h
  rw [cmi_symm,cmi,pair_unit,sub_eq_zero,moved_price] at h
  exact h.symm

theorem visible (l v : ℕ) :
    pointPrice q v - entropy q.paths univ (location q.model v) (words q.A l) ≤
      l * q.data.information := by
  have e := grid_bound q.ν q.model l v
  rw [prefix_info,cmi_symm,cmi,pair_unit] at e
  change _ ≤ l * (seen q.model).pointInfo (Line.bernoulli q.ν) 1
  rw [first_info]
  exact e

variable {q} {l a b : ℕ} {T : Set (Path q.A)} (B : Band q l a b T)
include B

theorem Band.following (u : ℕ) :
    entropy q.paths univ (location q.model (u+a))
      ((words q.A l).pair (Grid.moved (location q.model u) l)) ≤
        three + (1 + q.paths.real Tᶜ * (a+2)) := by
  apply local_cost q.paths B.meas u a (location_at q.model _)
  · intro x y h
    exact (q.forward_prefix h.1).trans
      (Phase.close ((location_at q.model u (shift l x) (shift l y)).mp h.2).symm)
  intro x hx y _ h
  rw [split_period,mul_comm]
  exact (B.close_same hx h.1).trans (mul_le_mul_of_nonneg_left
    (Phase.close ((location_at q.model u (shift l x) (shift l y)).mp h.2).symm) (period_pos _).le)

/-- Deterministic length suffices. The loss on the exceptional event
is proportional to the width of the window, independent of its origin. -/
theorem Band.increment (u : ℕ) :
    pointPrice q (u+a) - pointPrice q u ≤
      l * q.data.information + (three + (1 + q.paths.real Tᶜ * (a+2))) := by
  have h := Shared.signal q.paths (location q.model (u+a)) (words q.A l)
      (Grid.moved (location q.model u) l)
  rw [fresh_grid] at h
  linarith only [h,visible q l (u+a),B.following u]

theorem Band.recover (u : ℕ) :
    entropy q.paths univ (Grid.moved (location q.model u) l)
      ((words q.A l).pair (location q.model (b+u))) ≤
        three + (1 + q.paths.real Tᶜ * (u+1)) := by
  refine grid_cost q.paths B.meas _ (fun x => q.output_in (shift l x))
    (fun x y => location_at q.model u (shift l x) (shift l y)) _ ?_
  intro x hx y _ h
  have back := B.far_same hx h.1
  have near := Phase.close ((location_at q.model (b+u) x y).mp h.2).symm
  have h' := back.trans (mul_le_mul_of_nonneg_left near (by positivity))
  rw [shift_period (Nat.le_add_right b u),Nat.add_sub_cancel_left] at h'
  exact h'

theorem Band.reverse_estimate (u : ℕ) :
    pointPrice q u ≤ entropy q.paths univ (location q.model (b+u)) (words q.A l) +
      (three + (1 + q.paths.real Tᶜ * (u+1))) := by
  have h := Shared.signal q.paths (Grid.moved (location q.model u) l)
    (words q.A l) (location q.model (b+u))
  rw [fresh_grid,add_comm] at h
  exact h.trans (add_le_add le_rfl (B.recover u))

end DistinctPressure.PacketGain.Clock
