import ConditionalPowers.OriginalFrostmanRestriction
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Measure Metric ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace ConditionalPowers.OriginalFrostmanPieces
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
def piece (μ:Measure X) (p:ℝ) (δ:ℝ):Set X:={x|∀ q:ℚ,0<(q:ℝ) → (q:ℝ)<δ → μ.real (ball x (q:ℝ))≤(q:ℝ)^p}
theorem measurable (μ:Measure X) [IsFiniteMeasure μ] (p δ:ℝ):MeasurableSet (piece μ p δ):=by
  have ballMass (q:ℚ):Measurable (fun x:X=>μ.real (ball x (q:ℝ))):=by
    have M:MeasurableSet {z:X×X|dist z.2 z.1<(q:ℝ)}:=isOpen_lt (continuous_snd.dist continuous_fst) continuous_const |>.measurableSet
    exact (measurable_measure_prodMk_left (ν:=μ) M).ennreal_toReal
  simpa only [piece,setOf_forall] using MeasurableSet.iInter (fun q:ℚ=>MeasurableSet.iInter (fun _h:0<(q:ℝ)=>MeasurableSet.iInter (fun _h':(q:ℝ)<δ=>measurableSet_le (ballMass q) measurable_const)))
omit [SecondCountableTopology X] [BorelSpace X] in
theorem bound (μ:Measure X) [IsFiniteMeasure μ] {p δ:ℝ} (hp:0≤p) {x:X} (hx:x∈piece μ p δ) {r:ℝ} (hr:0<r) (hd:r<δ):μ.real (ball x r)≤(2*r)^p:=by
  obtain ⟨q,lo,hi⟩:=exists_rat_btwn (lt_min (by linarith : r<2*r) hd)
  exact ((measureReal_mono (ball_subset_ball lo.le)).trans (hx q (hr.trans lo) (hi.trans_le (min_le_right ..)))).trans
    (Real.rpow_le_rpow (hr.trans lo).le (hi.le.trans (min_le_left ..)) hp)
/-- Restrict and normalize a positive uniform piece. The Frostman estimate is for every centre, including centres not in the carrier. -/
theorem probability (μ:Measure X) [IsFiniteMeasure μ] (K:Set X) (mb:MeasurableSet K) {p δ:ℝ} (hp:0≤p) (hd:0<δ)
    (nz:μ (K∩piece μ p δ)≠0):∃ ν:Measure X,IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈K) ∧
      ∃ C:ℝ,∀ z r,0<r → r≤1 → ν.real (ball z r)≤C*r^p:=by
  let A:=K∩piece μ p δ
  have ma:MeasurableSet A:=mb.inter (measurable _ _ _)
  let ν:=cond μ A
  letI:IsProbabilityMeasure ν:=cond_isProbabilityMeasure nz
  let c:=((μ A)⁻¹).toReal
  refine ⟨ν,inferInstance,(ae_cond_mem (μ:=μ) ma).mono (fun _ h=>h.1),max (c*4^p) ((2/δ)^p),?_⟩
  intro z r hr _
  by_cases small:2*r<δ
  · by_cases em:(ball z r∩A).Nonempty
    · obtain ⟨x,hxz,ha⟩:=em
      have sub:ball z r⊆ball x (2*r):=by
        intro y hy;apply mem_ball.mpr;exact (dist_triangle_right y x z).trans_lt (by linarith [mem_ball.mp hy,mem_ball.mp hxz])
      have bd:(μ.restrict A).real (ball z r)≤(4*r)^p:=by
        have le:(μ.restrict A).real (ball z r)≤μ.real (ball z r):=ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
        exact (le.trans (measureReal_mono sub)).trans (by simpa only [show 2*(2*r)=4*r by ring] using bound μ hp ha.2 (by linarith : 0<2*r) small)
      change (((μ A)⁻¹:ℝ≥0∞) • μ.restrict A).real (ball z r)≤_
      rw [measureReal_ennreal_smul_apply,Real.mul_rpow (by norm_num) hr.le] at *
      exact (mul_le_mul_of_nonneg_left bd ENNReal.toReal_nonneg).trans (by dsimp [c];rw [←mul_assoc];gcongr;exact le_max_left _ _)
    · have z0:(μ.restrict A) (ball z r)=0:=by rw [Measure.restrict_apply measurableSet_ball,not_nonempty_iff_eq_empty.mp em,measure_empty]
      change (((μ A)⁻¹:ℝ≥0∞) • μ.restrict A).real (ball z r)≤_
      rw [measureReal_ennreal_smul_apply,Measure.real,z0,ENNReal.toReal_zero,mul_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hr.le _)
  · have one:1≤(2/δ*r)^p:=Real.one_le_rpow (by rw [div_mul_eq_mul_div,le_div_iff₀ hd];linarith) hp
    rw [Real.mul_rpow (by positivity) hr.le] at one
    exact (show ν.real (ball z r)≤1 by simpa using measureReal_mono (μ:=ν) (subset_univ (ball z r))).trans (one.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)))
#print axioms probability
end ConditionalPowers.OriginalFrostmanPieces
