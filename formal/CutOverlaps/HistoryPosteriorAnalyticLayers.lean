import CutOverlaps.HistoryPosteriorAnalyticRows

/-! Sum over any increasing levels, with no fixed final scale, no
minimum atom mass, and no common row width, guard pattern or report. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open DistinctPressure.PacketGain.Guarding CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior.Analytic
open Components Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {n m d l k u t M : ℕ}
    {r : Atlas G} (z : r.Reserve)

variable {Y : Type*} [Fintype Y] [Nonempty Y] {p : Y → ℝ}

theorem layers (a : Target G M n Y) (live : 1 ≤ M) (long : 1 ≤ gamma z*l)
    (hp : ∀ x, 0 < p x) (total : ∑ x, p x = 1)
    (level : ℕ → ℕ) (inc : Monotone level) (N : ℕ) (d m : Fin N → ℕ)
    (e : ∀ i : Fin N, RowTest z a (d i) l (m i) (level i) (level (i.val+1))) :
    CollisionSum.entropy p (a.tag (level N)) - CollisionSum.entropy p (a.tag (level 0)) ≤
      factor M n (Pressure.bits M+2) (gamma z*l) * (∑ i : Fin N, (e i).per p) +
      2*tolerance (2*n) := by
  let R := fun i : ℕ => if hi : i<N then (e ⟨i,hi⟩).per p else 0
  have avg : ∑ i : Fin N, (e i).per p = ∑ i ∈ Finset.range N, R i := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp only [R,dif_pos i.isLt]
  rw [avg]
  have wide : 1 ≤ (M:ℝ) := by exact_mod_cast live
  have nn := Pressure.bits_one.symm.le.trans (Pressure.bits_le zero_lt_one wide)
  have rate : 0 ≤ Pressure.bits M + 2 := by positivity
  apply cumulative p (fun i => a.tag (level i)) (fun i => a.tag (level i))
    (fun i x => a.parent (inc (Nat.le_succ i)) x) R N wide (by exact_mod_cast a.card)
    (zero_lt_one.trans_le long)
  · intro i hi
    rw [show R i = (e ⟨i,hi⟩).per p from dif_pos hi]
    exact (e ⟨i,hi⟩).nonnegative hp
  intro i hi
  rw [show R i = (e ⟨i,hi⟩).per p from dif_pos hi]
  refine ((e ⟨i,hi⟩).iid hp total rate).trans (add_le_add_right ?_ _)
  split
  · exact le_rfl
  · exact slack_nonnegative _ _

end CutOverlaps.History.Posterior.Analytic
