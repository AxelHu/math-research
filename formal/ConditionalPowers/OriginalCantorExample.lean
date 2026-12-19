import ConditionalPowers.OriginalCantorNull
import ConditionalPowers.OriginalCantorDimension
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Measure
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalCantorExample
open OriginalCantorCoding OriginalCantorPrefixes OriginalCantorSource OriginalCantorDimension FibreMeasure
def cyl (r:ℝ) (n:ℕ) (w:Fin n→Fin 2):Set ℝ:=code r '' {x | ∀ i:Fin n,x i=w i}
theorem upper {r s:ℝ} (hr:0<r) (cut:r<1/2) (hs:0<s) (rel:r^s=(2:ℝ)⁻¹):
    hausdorffMeasure s (range (code r))≤1:=by
  let ε:=fun n:ℕ=>ENNReal.ofReal (r^n)
  have one:r<1:=by linarith
  have ht:Tendsto ε atTop (𝓝 0):=by simpa [ε] using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le one)
  have cover (n):range (code r)⊆⋃ w,cyl r n w:=by
    rintro _ ⟨x,rfl⟩;exact mem_iUnion.mpr ⟨fun i=>x i,x,fun _=>rfl,rfl⟩
  have diam (n) (w:Fin n→Fin 2):ediam (cyl r n w)≤ε n:=by
    apply ediam_le_of_forall_dist_le
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact diameter hr cut n x y (fun j hj=>(hx ⟨j,hj⟩).trans (hy ⟨j,hj⟩).symm)
  have cost (n:ℕ):(∑ w,ediam (cyl r n w)^s)≤1:=by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun w _=>ENNReal.rpow_le_rpow (diam n w) hs.le)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
    change (↑(2^n:ℕ):ℝ≥0∞) * (ENNReal.ofReal (r^n))^s=1
    rw [←ENNReal.ofReal_natCast,ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr.le _) hs.le,←ENNReal.ofReal_mul (by positivity),Nat.cast_pow,powers hr rel,←mul_pow]
    norm_num
  exact (hausdorffMeasure_le_liminf_sum s (range (code r)) ε ht (cyl r) (Eventually.of_forall diam) (Eventually.of_forall cover)).trans (liminf_le_of_frequently_le (Eventually.of_forall cost).frequently)
theorem realize {s:ℝ} (hs:0<s) (hl:s<1):∃ r:ℝ,0<r ∧ r<1/2 ∧
    (∀ x,code r x=(1-r)*digit (x 0)+r*code r (shift x)) ∧ IsCompact (range (code r)) ∧
    volume (range (code r))=0 ∧ IsProbabilityMeasure (source r) ∧ (∀ᵐ y ∂source r,y∈range (code r)) ∧
    exactLocal (source r) s ∧ dimH (range (code r))=ENNReal.ofReal s:=by
  let r:ℝ:=(1/2:ℝ)^(1/s)
  have rp:0<r:=Real.rpow_pos_of_pos (by norm_num) _
  have cut:r<1/2:=Real.rpow_lt_self_of_lt_one (by norm_num) (by norm_num) ((one_lt_div hs).mpr hl)
  have rel:r^s=(2:ℝ)⁻¹:=by dsimp only [r];rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),div_mul_cancel₀ 1 hs.ne',Real.rpow_one];ring
  have hn:=OriginalCantorNull.attractor rp cut
  have prob:=probability rp.le (by linarith : r<1);letI : IsProbabilityMeasure (source r):=prob
  have car:=carried rp.le (by linarith : r<1)
  have ed:=OriginalCantorDimension.exact rp cut hs rel
  refine ⟨r,rp,cut,recur rp.le (by linarith),hn.1,hn.2.2.2,prob,car,ed,le_antisymm ?_ ?_⟩
  · apply dimH_le_of_hausdorffMeasure_ne_top
    rw [Real.coe_toNNReal _ hs.le]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (upper rp cut hs rel)
  · apply FibreMeasure.mass_lower _ ed
    have eq:(source r) (range (code r))=1:=by rw [←measure_univ (μ:=source r)];exact measure_congr (eventuallyEq_univ.mpr car)
    rw [eq];exact one_ne_zero
#print axioms upper
#print axioms realize
end ConditionalPowers.OriginalCantorExample
