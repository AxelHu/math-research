import ConditionalPowers.OriginalFixedRankLift
import ConditionalPowers.AffineTubeGrid
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset Metric
open scoped Classical ENNReal NNReal
namespace ConditionalPowers.OriginalAffineWindowTube
open AffineTubeGrid
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- For every fixed-rank operator in a compact family, a same-resolution
ball after dilation by M costs only a fixed number of the width M⁻²
parallel affine tubes of Lemma 6.1. Ball centers outside the operator
range are permitted. -/
theorem tube_cap (S:Set (E→L[ℝ]F)) (hS:IsCompact S) (q:ℕ) (hq:∀ A∈S,Module.finrank ℝ A.toLinearMap.range=q) :
    ∃ C:ℝ≥0∞,C<∞ ∧ ∀ A∈S,∀ (M:ℝ),0<M → ∀ (μ:Measure E) (K:ℝ≥0∞),
    (∀ P:AffineSubspace ℝ E,(P:Set E).Nonempty → Module.finrank ℝ P.direction+q=Module.finrank ℝ E →
        μ (tube P (M⁻¹*M⁻¹))≤K) →
    ∀ a:E,∀ y:F,μ {x|dist (M • A (x-a)) y≤M⁻¹}≤C*K := by
  classical
  obtain ⟨B,hB,H⟩:=OriginalFixedRankLift.compact S hS q hq
  let C:=ENNReal.ofReal ((1+4*B)^Module.finrank ℝ E)
  refine ⟨C,ENNReal.ofReal_lt_top,?_⟩
  intro A hA M hM μ K ht a y
  let r:ℝ≥0:=⟨M⁻¹*M⁻¹,by positivity⟩
  have hr:0<r:=by exact_mod_cast (show 0<M⁻¹*M⁻¹ by positivity)
  let E₀:={x:E|dist (M • A (x-a)) y≤M⁻¹}
  change μ E₀≤_
  by_cases h:E₀.Nonempty
  · obtain ⟨z,hz⟩:=h
    obtain ⟨D,hcover,hcard⟩:=BallCover.finite_ball_cover (0:E) (2*B*r) (by positivity) r hr
    let P:=fun u:E=>AffineSubspace.mk' (z+u) A.ker
    have hsub:E₀⊆⋃ u∈D,tube (P u) r:=by
      intro x hx
      have he:‖A (x-z)‖≤2*(r:ℝ):=by
        have H₀:=dist_triangle_right (M • A (x-a)) (M • A (z-a)) y
        have hd:dist (M • A (x-a)) (M • A (z-a))=M*‖A (x-z)‖:=by
          rw [dist_eq_norm,←smul_sub,←map_sub,show x-a-(z-a)=x-z by abel,norm_smul_of_nonneg hM.le]
        have ha:M*‖A (x-z)‖≤2*M⁻¹:=by rw [hd] at H₀;exact H₀.trans ((add_le_add hx hz).trans_eq (by ring))
        change ‖A (x-z)‖≤2*(M⁻¹*M⁻¹)
        exact (le_div_iff₀' hM).mpr ha |>.trans_eq (by ring)
      obtain ⟨w,hw,hn⟩:=H A hA (A (x-z)) ⟨x-z,rfl⟩
      have hnorm:‖w‖≤2*B*r:=hn.trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (by ring))
      obtain ⟨u,hu,hw'⟩:=Set.mem_iUnion₂.mp (hcover (show w∈closedBall (0:E) (2*B*r) by simpa only [mem_closedBall,dist_zero_right] using hnorm))
      refine Set.mem_iUnion₂.mpr ⟨u,hu,?_⟩
      let t:=x-w+u
      have hm:t∈P u:=by
        apply AffineSubspace.mem_mk'.mpr;change A (x-w+u-(z+u))=0
        rw [show x-w+u-(z+u)=(x-z)-w by abel,map_sub,hw,sub_self]
      have dh:dist x t=dist w u:=by simp only [t,dist_eq_norm];congr 1;abel
      exact (infDist_le_dist_of_mem (x:=x) hm).trans (dh ▸ Metric.mem_closedBall.mp hw')
    have rank:Module.finrank ℝ A.ker+q=Module.finrank ℝ E:=by
      have hf:=A.toLinearMap.finrank_range_add_finrank_ker;rw [hq A hA] at hf;omega
    have hcd:(D.card:ℝ≥0∞)≤C:=hcard.trans_eq (by dsimp only [C];congr 2;field_simp; ring)
    calc
      μ E₀≤∑ u∈D,μ (tube (P u) r):=(measure_mono hsub).trans (measure_biUnion_finset_le ..)
      _ ≤ ∑ _u∈D,K:=sum_le_sum fun u _=>ht (P u) (AffineSubspace.mk'_nonempty ..) (by change Module.finrank ℝ (AffineSubspace.mk' (z+u) A.ker).direction+q=_;rw [AffineSubspace.direction_mk'];exact rank)
      _ ≤ _:=by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_left hcd K
  · simp [Set.not_nonempty_iff_eq_empty.mp h]
#print axioms tube_cap
end ConditionalPowers.OriginalAffineWindowTube
