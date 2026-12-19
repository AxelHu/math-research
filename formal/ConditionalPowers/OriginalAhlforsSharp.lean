import ConditionalPowers.MassPacking
import ConditionalPowers.OriginalCantorDimension
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Measure Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalAhlforsSharp
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
/-- Uniform ball control only on the actual carrier. Constants and cutoff may depend on the factor. -/
def Bounds (μ:Measure X) (S:Set X) (s:ℝ):Prop:=∃ l u b:ℝ,0<l ∧ 0<u ∧ 0<b ∧
  ∀ x∈S,∀ r:ℝ,0<r → r≤b → l*r^s≤μ.real (ball x r) ∧ μ.real (ball x r)≤u*r^s
/-- A lower ball estimate at *every* carrier point bounds the Hausdorff measure from above, using pairwise disjoint half-radius balls. -/
theorem boundedMeasure (μ:Measure X) [IsProbabilityMeasure μ] (S:Set X) {s:ℝ} (hs:0≤s) (h:Bounds μ S s):
    hausdorffMeasure s S≠∞:=by
  classical
  obtain ⟨l,u,b,hl,_,hb,all⟩:=h
  let r:=fun n:ℕ=>b*(1/2:ℝ)^n
  have rp (n):0<r n:=by dsimp [r];positivity
  have rb (n):r n≤b:=by simpa [r] using mul_le_mul_of_nonneg_left (show (1/2:ℝ)^n≤1 from pow_le_one₀ (by norm_num) (by norm_num)) hb.le
  have w (n):0<l*((r n)/2)^s:=mul_pos hl (rpow_pos_of_pos (half_pos (rp _)) _)
  have net (n):∃ A:Finset X,S⊆⋃ x∈A,ball x (r n) ∧ (A.card:ℝ)*(l*((r n)/2)^s)≤1:=by
    have em (x) (hx:x∈S):ENNReal.ofReal (l*((r n)/2)^s)≤μ (ball x ((r n)/2)):=by
      rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact (all x hx _ (half_pos (rp _)) (by linarith [rp n,rb n])).1
    obtain ⟨A,_,sub,cap⟩:=MassPacking.cover_of_mass μ S (r:=r n) (ENNReal.ofReal_pos.mpr (w n)).ne' ENNReal.ofReal_ne_top em
    refine ⟨A,sub,?_⟩
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (w n).le] using ENNReal.toReal_mono (measure_ne_top μ univ) cap
  choose A sub cap using net
  let f:=fun n (x:{x//x∈A n})=>ball x.val (r n)
  have cov (n):S⊆⋃ x,f n x:=by
    intro y hy;obtain ⟨x,hx⟩:=mem_iUnion.mp (sub n hy);obtain ⟨hx,mb⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨⟨x,hx⟩,mb⟩
  have dia (n) (x):ediam (f n x)≤ENNReal.ofReal (2*r n):=by
    apply ediam_le_of_forall_dist_le
    intro v hv z hz
    linarith [mem_ball.mp hv,mem_ball.mp hz,dist_triangle_right v z x.val]
  have k:0<(4:ℝ)^s/l:=div_pos (rpow_pos_of_pos (by norm_num) _) hl
  have cost (n):(∑ x,ediam (f n x)^s)≤ENNReal.ofReal (4^s/l):=by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun x _=>ENNReal.rpow_le_rpow (dia n x) hs)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,←ENNReal.ofReal_natCast,ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hl]
    have pow:(2*r n)^s=4^s*(r n/2)^s:=by rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤4) (half_pos (rp n)).le];congr 1;ring
    rw [pow]
    have le:=mul_le_mul_of_nonneg_left (cap n) (rpow_nonneg (by norm_num : (0:ℝ)≤4) s)
    linarith only [le]
  have tend:Tendsto (fun n=>ENNReal.ofReal (2*r n)) atTop (𝓝 0):=by
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    simpa [r] using ENNReal.tendsto_ofReal ((ht.const_mul b).const_mul 2)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hausdorffMeasure_le_liminf_sum s S _ tend f (Eventually.of_forall dia) (Eventually.of_forall cov)).trans (liminf_le_of_frequently_le (Eventually.of_forall cost).frequently))
#print axioms boundedMeasure
end ConditionalPowers.OriginalAhlforsSharp
