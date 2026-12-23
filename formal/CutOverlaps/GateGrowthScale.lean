import CutOverlaps.GateGrowthProduct

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

open DistinctPressure DistinctPressure.PacketGain Pressure Pressure.Interval History
open MobiusOverlaps.Cuts
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {J c : ℕ} {η δ ε : ℝ}

open TestGeometry Angles Components
variable {K : Set unitInterval} {m : ℕ} {p : Line.SwapPair G.map}

omit [Fintype σ] in
theorem sizes (p : Line.SwapPair G.map)
    (D : Distortion.Data G.map Line.segment) :
    ∃ c : ℕ, period c ≤ p.lo * tolerance (1 + Tail.margin D) ∧ p.hi ≤ 2^c := by
  obtain ⟨c,h⟩ := dyadic (lt_min (mul_pos p.lo_pos (tolerance_pos (1 + Tail.margin D)))
    (inv_pos.mpr p.hi_pos))
  refine ⟨c,h.trans (min_le_left _ _),?_⟩
  have t := h.trans (min_le_right _ _)
  rw [period,tolerance_nat,one_div,inv_pow,inv_le_inv₀ (by positivity) p.hi_pos] at t
  exact t

theorem level_piece (D : Distortion.Data G.map Line.segment)
    (live : K.Nonempty) (pre : G.family.system.Preimages K) (j : ℕ) :
    ∃ U : Piece G, ∀ x y : unitInterval,
      (period j * tolerance (1 + Tail.margin D)) * dist x y ≤ dist (U.act x) (U.act y) ∧
        dist (U.act x) (U.act y) ≤ period j * dist x y := by
  obtain ⟨z,hz⟩ := live
  obtain ⟨U,large,small,_⟩ := Tail.around D pre hz (Nat.succ_pos j)
  rw [Nat.cast_succ] at large small
  refine ⟨U,fun x y => ⟨?_,?_⟩⟩
  · rw [period,←Grid.tolerance_add]
    exact (mul_le_mul_of_nonneg_right (tolerance_anti (by linarith only [small]))
      dist_nonneg).trans (Tail.inverse D U x y)
  exact (Tail.forward U x y).trans (mul_le_mul_of_nonneg_right
    (tolerance_anti (by linarith only [large])) dist_nonneg)

theorem ready (p : Line.SwapPair G.map) (D : Distortion.Data G.map Line.segment)
    (live : K.Nonempty) (pre : G.family.system.Preimages K) :
    ∃ c : ℕ, Ready G c := by
  obtain ⟨c,lo,hi⟩ := sizes p D
  obtain ⟨L,hl⟩ := realize_pair p
  choose T ht using level_piece D live pre
  refine ⟨c,fun J => ⟨L,fun j => T j.val,?_⟩⟩
  intro A j u v
  have pair := after_outer (p := p) hl A ((T j.val).act u) ((T j.val).act v)
  obtain ⟨lower,upper⟩ := ht j.val u v
  constructor
  · rw [split_period]
    refine le_trans ?_ pair.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lower p.lo_pos.le)
    rw [←mul_assoc p.lo,mul_left_comm p.lo]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (period_pos _).le)
      dist_nonneg
  refine pair.2.trans ((mul_le_mul_of_nonneg_left upper p.hi_pos.le).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (period_pos _).le)
    dist_nonneg

end CutOverlaps.GateGrowth
