import CutOverlaps.HistoryOrientObserve

/-! A child is inexpensive only when it is inexpensive in
both orientations. Charge the union of expensive children
to the sum of the two conditional information increments. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Step.Plane
open DistinctPressure.PacketGain.Clock (Inspect light light_pair light_mass
  light_meas pay_heavy multiplier multiplier_nn split_period)
variable {X Y S : Type}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {N L m k F A u e J : ℕ} {a h η β δ ε c : ℝ}

open Sets.Scan (plane plane_dist plane_close)
open GateGrowth (bin_digit)
variable (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (y : Y → ℂ)

variable (proj : PlaneGain.Code) (x : X → GridPoint) (d : Bool → Y → ℂ)

variable (M : Choice a h η F)

theorem charged (geom : Frame y d a h) (pa : 0 < a) (ph : 0 < h) (pe : 0 < η)
    (fit : Ready M A e) (le : u ≤ N) (depth : M.K ≤ N-u)
    (signal : η ≤ contrast μ x (2^(N-u)))
    (kept : ∀ b, PlaneGain.Fits proj x N (d b)) :
    level Q y (u+A+F) - level Q y (u+A) ≤
      5 + multiplier 2 F M.gain *
        (payment μ Q y proj x (d false) N (u+A) (F+e) +
          payment μ Q y proj x (d true) N (u+A) (F+e)) := by
  let m := u+A
  let U := row X y m
  let V := row X y (m+(F+e))
  let T := fun b => DistinctPressure.PacketGain.Clock.light (μ.prod Q) (noise proj x (d b) N) U V M.gain
  let price := fun b => payment μ Q y proj x (d b) N m (F+e)
  have r : V.refines U := monotone y (Nat.le_add_right _ _)
  have rare (b) : (μ.prod Q).real (T b)ᶜ ≤ price b / Step.reward 1 M.gain :=
    (le_div_iff₀ (Step.reward_pos one_pos M.gain_pos)).mpr (by
      rw [mul_comm]; exact pay_heavy (μ.prod Q) _ r M.gain)
  have few : (μ.prod Q).real (T false ∩ T true)ᶜ ≤
      (price false+price true) / Step.reward 1 M.gain := by
    rw [compl_inter,add_div]
    exact (measureReal_union_le _ _).trans (add_le_add (rare false) (rare true))
  have valid {t : X × Y} (ht : t ∈ T false ∩ T true) (b) : t ∈ T b := by
    cases b
    · exact ht.1
    exact ht.2
  have stable (s) (hs : s ∈ T false ∩ T true) (t) (ht : t ∈ T false ∩ T true)
      (same : t ∈ U.atPoint s) (i : Fin 2) :
      |pointVector X y s i - pointVector X y t i| ≤ period (m+F) := by
    by_contra! far
    obtain ⟨b,g,known,unit,bound⟩ := observe μ Q y proj x d M geom pa ph pe fit le depth
      signal kept same (light_mass r hs.1) (light_mass r ht.1) far
    exact bound.not_gt (light_pair r M.gain_pos (min_le_right _ _)
      (valid hs b) (valid ht b) same known unit)
  have meas (b) : MeasurableSet (T b) := light_meas (μ.prod Q) _ r _
  have read := (inspect X y m).nested (inspect X y (m+F)) (Nat.le_add_right _ _)
  rw [difference μ Q]
  refine (read.except (μ.prod Q) (show m+F=m+F+0 by omega) ((meas false).inter (meas true))
    (fun _ _ h => (inspect X y m).range h) stable).trans ?_
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right few (by positivity))))
  unfold multiplier price m
  push_cast
  exact le_of_eq (by ring)

end CutOverlaps.History.Oriented
