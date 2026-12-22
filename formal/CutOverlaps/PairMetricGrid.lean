import CutOverlaps.PairMetricSlope

/-! Round the two strict slopes to integer levels and pass from
finite readings to honest metric balls. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Phase

open Components Cells Information Angles
variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}

namespace ScaleData

variable (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] [Nonempty A]
    [Fintype A] [MeasurableSingletonClass A] in
theorem monotone (s : Presentation f I) (p : Process A) :
    ∀ᵐ x ∂p.law, Monotone (fun n => fee s p n x) := by
  filter_upwards [ae_all_iff.mpr (fun n => Angles.live_ae p.law (s.coding.cell 0 n))]
    with x live
  intro i j le
  simp only [fee,one_score]
  exact bit_order (live j) (measureReal_mono ((s.coding.scales 0).nested le x))

theorem grid_point_lower {t : ℝ} (lt : t < d.dimension) :
    ∀ᵐ x ∂p.law, ∀ᶠ L : ℕ in atTop, L*t ≤ fee s p L x := by
  by_cases ht : 0 < t
  · have pos := d.positive
    obtain ⟨a,c,above,gap,small⟩ := ProfileArithmetic.slopes pos
      (show t < d.projected / d.χ from lt)
    have fine : ∀ᶠ n : ℕ in atTop, n*a ≤ (⌈n*a⌉₊:ℝ) := Eventually.of_forall fun _ => Nat.le_ceil _
    have low := d.fine_slope (L := fun n => ⌈n*a⌉₊) above fine small
    filter_upwards [low,monotone s p] with x hx mono
    exact ProfileArithmetic.ceil_lower mono (pos.trans above) ht gap hx
  refine ae_of_all _ fun x => Eventually.of_forall fun L => ?_
  rw [fee,one_score]
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp ht)).trans
    (bits_nonneg measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))

theorem grid_point_upper {t : ℝ} (gt : d.dimension < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ L : ℕ in atTop, fee s p L x ≤ L*t := by
  have nn := d.proj_nonnegative
  obtain ⟨a,c,pos,below,large,gap⟩ :=
    ProfileArithmetic.upper_slopes d.positive nn gt
  have coarse : ∀ᶠ n : ℕ in atTop, (⌊n*a⌋₊:ℝ) ≤ n*a :=
    Eventually.of_forall fun _ => Nat.floor_le (by positivity)
  have up := d.coarse_slope (L := fun n => ⌊n*a⌋₊) below coarse large
  filter_upwards [up,monotone s p] with x hx mono
  exact ProfileArithmetic.floor_upper mono pos (nn.trans_lt large) gap hx

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty A]
    [Fintype A] [MeasurableSingletonClass A] in
theorem lives (s : Presentation f I) (p : Process A) :
    ∀ᵐ x ∂p.law, ∀ L, 0 < p.law.real (s.nearBall x L) := by
  apply ae_all_iff.mpr
  intro L
  filter_upwards [Angles.live_ae p.law (s.coding.cell 0 (L+2))] with x pos
  exact pos.trans_le (measureReal_mono (s.fine_inside x L))

theorem dyadic_balls :
    ∀ᵐ x ∂p.law, Tendsto (fun L : ℕ => bits (p.law.real (s.nearBall x L)) / L)
      atTop (𝓝 d.dimension) := by
  apply almost_limit
  · intro t lt
    obtain ⟨a,ta,low⟩ := exists_between lt
    filter_upwards [d.grid_point_lower low,
      s.tube_price p d.meas (sub_pos.mpr ta),lives s p] with x hx hm hp
    filter_upwards [hx,hm] with L h k
    have grow := bit_order (hp L)
      (measureReal_mono (s.tube_contains L ((s.coding.cell 0 L).mem x)))
    rw [fee,one_score] at h
    linarith only [grow,h,k]
  intro t gt
  obtain ⟨a,high,at'⟩ := exists_between gt
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*a/(t-a)))
  filter_upwards [d.grid_point_upper high,
    ae_all_iff.mpr (fun L => Angles.live_ae p.law (s.coding.cell 0 L))] with x hx alive
  obtain ⟨N,ready⟩ := eventually_atTop.1 hx
  filter_upwards [big,eventually_ge_atTop N] with L le ge
  have h := ready (L+2) (by omega)
  rw [fee,one_score,Nat.cast_add,Nat.cast_ofNat] at h
  have upper := bit_order (alive (L+2)) (measureReal_mono (s.fine_inside x L))
  linarith only [upper,h,(div_le_iff₀ (sub_pos.mpr at')).mp le]


end ScaleData
end CutOverlaps.Phase
