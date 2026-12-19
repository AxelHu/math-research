import ConditionalPowers.OriginalFrostmanRoot
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric
open scoped ENNReal NNReal BigOperators
namespace ConditionalPowers.OriginalDyadicRootContent
open OriginalFrostmanDyadic OriginalFrostmanContent TubeGridLabels
def rate (p:ℝ):ℝ:=(1/2:ℝ)^p
theorem rate_pos (p:ℝ):0<rate p:=Real.rpow_pos_of_pos (by norm_num) _
theorem rate_at (p:ℝ) (n:ℕ):((1/2:ℝ)^n)^p=(rate p)^n:=by
  rw [←Real.rpow_natCast (1/2:ℝ),←Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast];rfl
theorem enough (b:ℕ) {p:ℝ} (le:p≤b):1≤rate p*Fintype.card (Bits b):=by
  have cp:Fintype.card (Bits b)=2^b:=by simp [Bits]
  have h:(2:ℝ)^p≤(2:ℝ)^b:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) le
  rw [cp,rate,one_div,Real.inv_rpow (by norm_num)];push_cast
  rw [←div_eq_inv_mul,le_div_iff₀ (by positivity)];simpa using h
theorem source {b:ℕ} {K:Set (E b)} {p:ℝ} (hp:0≤p) (mass:hausdorffMeasure p K≠0):
    ∃ (M:OuterMeasure (E b)) (R:ℝ) (i:Index b) (C:ℝ≥0∞),0<R ∧ C≠⊤ ∧ M (cell K R i [])≠0 ∧
      ∀ w,M (cell K R i w)≤C*ENNReal.ofReal ((rate p)^w.length):=by
  classical
  obtain ⟨δ,hd,positive⟩:=start mass
  obtain ⟨η,ηpos,ηlt⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  have eta:0<(η:ℝ):=by exact_mod_cast (ENNReal.coe_pos.mp ηpos)
  let R:ℝ:=η/((b:ℝ)+1)
  have pos:0<R:=div_pos eta (by positivity)
  let M:OuterMeasure (E b):=trunc p δ
  have cover:K⊆⋃ i:Index b,cell K R i []:=by intro x hx;exact mem_iUnion.mpr ⟨tag (side R 0) x,hx,rfl⟩
  obtain ⟨i,yes⟩:∃ i:Index b,M (cell K R i [])≠0:=by
    by_contra! all
    exact positive (nonpos_iff_eq_zero.mp ((measure_mono (μ:=M) cover).trans (by simpa only [all,tsum_zero] using measure_iUnion_le (μ:=M) (fun i:Index b=>cell K R i []))))
  have bd (w:List (Bits b)):M (cell K R i w)≤ENNReal.ofReal ((((b:ℝ)+1)*side R w.length)^p):=by
    have dia:=diameter K pos i w
    have r:((b:ℝ)+1)*side R w.length≤η:=by
      calc
        _ ≤ ((b:ℝ)+1)*R:=mul_le_mul_of_nonneg_left (side_le pos.le _) (by positivity)
        _ = _:=by dsimp [R];field_simp
    have upper:ediam (cell K R i w)≤δ:=dia.trans ((ENNReal.ofReal_le_ofReal r).trans (by simpa using ηlt.le))
    rw [←ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (side_pos pos _).le) hp]
    exact (cap p upper).trans (ENNReal.rpow_le_rpow dia hp)
  let C:=ENNReal.ofReal ((((b:ℝ)+1)*R)^p)
  refine ⟨M,R,i,C,pos,ENNReal.ofReal_ne_top,yes,fun w=>(bd w).trans_eq ?_⟩
  dsimp [side,C]
  rw [←mul_assoc,Real.mul_rpow (by positivity) (by positivity),rate_at,ENNReal.ofReal_mul (by positivity)]
#print axioms source
end ConditionalPowers.OriginalDyadicRootContent
