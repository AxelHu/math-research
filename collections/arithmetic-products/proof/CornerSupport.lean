import CornerNinth

/-! Every neighbourhood of an actual collision has positive length of
bad slopes for d > 1/9, even if the particular collision is harmless. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio
open MultiplicativeConvolutions PrefixFrostmanMass CompactSubsystemDimension
open ProjectiveCharts
variable (p : Ratio)

theorem positive_ball {x r : ℝ} (hx : x ∈ p.F) (hr : 0 < r) :
    0 < p.raw (ball x r) := by
  obtain ⟨w,rfl⟩ := hx
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one).const_mul 2
  rw [mul_zero] at hp
  obtain ⟨n,hn⟩ := (hp.eventually_lt_const hr).exists
  rw [p.raw_eq,codedLaw, Measure.map_apply p.model.code_measurable measurableSet_ball]
  have sub : symbolic (first n w) ⊆ p.model.code ⁻¹' ball (p.model.code w) r := by
    intro v hv
    rw [mem_preimage,mem_ball,Real.dist_eq]
    exact (p.common n v w (funext hv)).trans_lt hn
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [mass]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness)))

theorem local_collisions (hd : 1/9 < p.d) {U : Set ℝ} (hu : IsOpen U)
    (ht : (U ∩ p.collisions).Nonempty) : 0 < volume (U ∩ p.collisions) := by
  obtain ⟨t,ht,hc⟩ := ht
  obtain ⟨x,hx,hxz,hxt⟩ := (p.collision_iff t).mp hc
  let z : X 1 := ![x,t*x]
  have hz : slope z = t := div_eq_of_eq_mul hxz rfl
  have cont : ContinuousAt slope z :=
    (continuous_apply 1).continuousAt.div (continuous_apply 0).continuousAt hxz
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (cont.preimage_mem_nhds (hu.mem_nhds (show slope z ∈ U by rwa [hz])))
  have hb : 0 < p.pair (ball z r) := by
    rw [pair,Measure.pi_ball _ _ hr,Fin.prod_univ_two]
    exact ENNReal.mul_pos (p.positive_ball hx hr).ne' (p.positive_ball hxt hr).ne'
  by_contra! h
  have hm := Measure.preimage_null_of_map_null slope_measurable.aemeasurable
    (p.slope_ac hd (nonpos_iff_eq_zero.mp h))
  have sub : ball z r ⊆ (slope ⁻¹' (U ∩ p.collisions)) ∪ {v | slope v ∉ p.collisions} := by
    intro y hy
    rcases em (slope y ∈ p.collisions) with hh|hh
    · exact Or.inl ⟨hs hy,hh⟩
    exact Or.inr hh
  exact hb.ne' (measure_mono_null sub (measure_union_null hm (ae_iff.mp p.slope_collision)))

theorem local_zero (hd : 1/9 < p.d) {U : Set ℝ} (hu : IsOpen U)
    (ht : (U ∩ p.collisions).Nonempty) :
    0 < volume (U ∩ {t | p.critical t = 0}) := by
  let A : Set ℝ := U ∩ {t | p.critical t = 0}
  let B : Set ℝ := U ∩ p.collisions
  have he : A =ᵐ[volume] B := by
    filter_upwards [p.zero_directions p.intersections] with t ht'
    exact propext (and_congr_right fun _ => ht')
  change 0 < volume A
  rw [measure_congr he]
  exact p.local_collisions hd hu ht

end Ratio
end CornerProjection
