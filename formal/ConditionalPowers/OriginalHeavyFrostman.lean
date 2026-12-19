import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalHeavyFrostman
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
def heavy (μ:Measure X) (p:ℝ):Set X:={x|∀ δ:ℝ,0<δ → ∃ r:ℝ,0<r ∧ r<δ ∧ ENNReal.ofReal (r^p)<μ (ball x r)}
omit [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace X] in
theorem diameter (x:X) {r:ℝ}:ediam (closedBall x (4*r))≤ENNReal.ofReal (8*r):=by
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  exact (dist_triangle_right y z x).trans (by linarith [mem_closedBall.mp hy,mem_closedBall.mp hz])
/-- A fine Vitali cover of the high-mass centres, paying with genuine disjoint balls under the given measure. -/
theorem cover (μ:Measure X) (p:ℝ) (δ:ℝ) (hp:0≤p) (hd:0<δ):
    ∃ (U:Set X) (r:X→ℝ),U.Countable ∧ (∀ x∈U,0<r x ∧ r x<δ) ∧
      heavy μ p⊆⋃ i:U,closedBall i.val (4*r i.val) ∧
      (∑' i:U,ediam (closedBall i.val (4*r i.val))^p)≤(8:ℝ≥0∞)^p*μ univ:=by
  classical
  let r:X→ℝ:=fun x=>if h:x∈heavy μ p then (h δ hd).choose else δ
  have spec (x) (hx:x∈heavy μ p):0<r x ∧ r x<δ ∧ ENNReal.ofReal ((r x)^p)<μ (ball x (r x)):=by simpa [r,hx] using (hx δ hd).choose_spec
  obtain ⟨U,sub,disj,cov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (heavy μ p) id r δ (fun x hx=>(spec x hx).2.1.le) 4 (by norm_num)
  have ct:U.Countable:=disj.countable_of_nonempty_interior (by
    intro x hx;refine ⟨x,?_⟩;apply mem_interior_iff_mem_nhds.mpr
    exact closedBall_mem_nhds x (spec _ (sub hx)).1)
  letI:Countable U:=ct.to_subtype
  refine ⟨U,r,ct,fun x hx=>⟨(spec x (sub hx)).1,(spec x (sub hx)).2.1⟩,?_,?_⟩
  · intro x hx;obtain ⟨b,hb,h⟩:=cov x hx
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,h (mem_closedBall_self (spec x hx).1.le)⟩
  · let T:U→Set X:=fun i=>closedBall i.val (r i.val)
    have dm:Pairwise (Disjoint on T):=fun a b ne=>disj a.property b.property (fun eq=>ne (Subtype.ext eq))
    have one (i:U):ediam (closedBall i.val (4*r i.val))^p≤(8:ℝ≥0∞)^p*μ (T i):=by
      have h:=spec _ (sub i.property)
      calc
        _ ≤ (ENNReal.ofReal (8*r i.val))^p:=ENNReal.rpow_le_rpow (diameter _) hp
        _ = (8:ℝ≥0∞)^p*ENNReal.ofReal ((r i.val)^p):=by
          rw [ENNReal.ofReal_mul (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ hp,ENNReal.ofReal_rpow_of_nonneg h.1.le hp];norm_num
        _ ≤ _:=mul_le_mul_right (h.2.2.le.trans (measure_mono ball_subset_closedBall)) _
    calc
      _ ≤ ∑' i:U,(8:ℝ≥0∞)^p*μ (T i):=ENNReal.tsum_le_tsum one
      _ = (8:ℝ≥0∞)^p*μ (⋃ i:U,T i):=by rw [ENNReal.tsum_mul_left,measure_iUnion dm (fun _=>isClosed_closedBall.measurableSet)]
      _ ≤ _:=mul_le_mul_right (measure_mono (subset_univ _)) _
/-- Every finite measure's centres with arbitrarily small p-heavy balls form a set of Hausdorff dimension at most p, with no hypothesis on the centre set. -/
theorem dimension (μ:Measure X) [IsFiniteMeasure μ] (p:ℝ≥0):dimH (heavy μ p)≤(p:ℝ≥0∞):=by
  classical
  let δ:ℕ→ℝ:=fun n=>(1/2:ℝ)^n
  have pos (n):0<δ n:=by dsimp [δ];positivity
  choose U r ct scale cov cost using fun n=>cover μ p (δ n) p.2 (pos n)
  letI (n:ℕ):Countable (U n):=(ct n).to_subtype
  let T:=fun (n:ℕ) (i:U n)=>closedBall i.val (4*r n i.val)
  have small:Tendsto (fun n=>ENNReal.ofReal (8*δ n)) atTop (𝓝 0):=by
    have h:Tendsto δ atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ENNReal.tendsto_ofReal (h.const_mul 8)
  have h:=hausdorffMeasure_le_liminf_tsum (p:ℝ) (heavy μ p) _ small T
    (Eventually.of_forall (fun n i=>(diameter i.val (r:=r n i.val)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (scale n i.val i.property).2.le (by norm_num)))))
    (Eventually.of_forall cov)
  apply dimH_le_of_hausdorffMeasure_ne_top
  exact ne_top_of_le_ne_top (by finiteness : (8:ℝ≥0∞)^(p:ℝ)*μ univ≠⊤) (h.trans (liminf_le_of_frequently_le (Eventually.of_forall cost).frequently))
#print axioms dimension
end ConditionalPowers.OriginalHeavyFrostman
