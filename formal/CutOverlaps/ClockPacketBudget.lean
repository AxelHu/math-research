import CutOverlaps.ClockPacketCoarse
import CutOverlaps.ClockPacketProfile

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
variable {K : Set unitInterval} {q : Source K} {l a b k m j v N : ℕ}
    {T : Set (Path q.A)} (B : Band q l a b T)

include B in
theorem Band.right_left {R : Cells (Path q.A)} (read : R.refines (address q l j))
    (small : j ≤ a) (room : 2 ≤ j) (high : j ≤ v) :
    entropy q.paths univ (location q.model v) R ≤
      (v:ℝ) - j + 2 + (three + (1 + q.paths.real Tᶜ * (j+1))) := by
  refine (grid_refinement q (show j-2 ≤ v by omega) R).trans ?_
  rw [Nat.cast_sub (by omega),Nat.cast_sub room,Nat.cast_ofNat,sub_sub_eq_add_sub,add_sub_right_comm]
  apply add_le_add le_rfl
  have c := Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le j 2)
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add c le_rfl) measureReal_nonneg)))
  apply grid_cost q.paths B.meas _ q.output_in (location_at q.model _)
  intro x hx y hy hit
  have near := Phase.close ((address_at q l j x y).mp (read x hit)).symm
  have e := fourfold (j-2)
  rw [Nat.sub_add_cancel room] at e
  rw [e]
  have cap : period a ≤ period j := tolerance_anti (by exact_mod_cast small)
  obtain ⟨u,h⟩ := abs_le.mp (B.left_close x hx)
  obtain ⟨s,t⟩ := abs_le.mp (B.left_close y hy)
  obtain ⟨p,r⟩ := abs_le.mp near
  exact abs_le.mpr ⟨by linarith [period_pos j],by linarith [period_pos j]⟩

theorem start_price (B : Band q (k+m) a b T) (small : j+2 ≤ a) (high : j ≤ v) :
    entropy q.paths univ (start q k m j) (blank _) ≤ pointPrice q v +
      (three + (1 + q.paths.real Tᶜ * (j+1)) + 2) + m * price q.ν id := by
  exact (Shared.pair q.paths _ _ _).trans (add_le_add
    ((Shared.joint q.paths _ (location q.model v)).trans
      (add_le_add le_rfl (B.left_right j small high))) (prefix_price q k m).le)

theorem residue {R : Cells (Path q.A)} (known : (words q.A l).refines R)
    {e d : ℝ} (cap : pointPrice q (v+N) ≤ pointPrice q v + pointPrice q N + e)
    (tail' : pointPrice q N ≤
      entropy q.paths univ (location q.model (v+N)) (words q.A l) + d) :
    cmi q.paths (words q.A l) (location q.model (v+N)) R ≤
      e + d + entropy q.paths univ (location q.model v) R := by
  have h := Shared.signal q.paths (location q.model (v+N)) R (location q.model v)
  have le := entropy_mono q.paths MeasurableSet.univ (location q.model (v+N)) (snd R (location q.model v))
  have exactPrice := refinement_cost q.paths (location_refines q.model (Nat.le_add_right v N))
  rw [cmi_symm,cmi,Cells.pair_comm R,absorbed known]
  unfold pointPrice at cap tail'
  linarith only [h,le,exactPrice,cap,tail']

theorem clock_cost (q : Source K) (l m v : ℕ) (R : Cells (Path q.A)) :
    cmi q.paths (words q.A l)
      ((location q.model v).pair (Grid.moved (words q.A m) l)) R ≤
        cmi q.paths (words q.A l) (location q.model v) R + m * price q.ν id := by
  rw [cmi_chain]
  apply add_le_add le_rfl
  rw [cmi_symm,cmi]
  refine (sub_le_self _ (entropy_nonneg q.paths MeasurableSet.univ _ _)).trans ?_
  rw [←prefix_price q l]
  apply entropy_mono q.paths MeasurableSet.univ
  intro x
  rw [blank_at]
  exact subset_univ _

end DistinctPressure.PacketGain.Clock
