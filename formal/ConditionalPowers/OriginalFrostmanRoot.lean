import ConditionalPowers.OriginalFrostmanDyadic
import ConditionalPowers.OriginalFrostmanContent
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric
open scoped ENNReal NNReal BigOperators
namespace ConditionalPowers.OriginalFrostmanRoot
open OriginalFrostmanDyadic OriginalFrostmanContent TubeGridLabels
theorem data {b:ℕ} {K:Set (E b)} {p:ℝ} (hp:0≤p) (mass:hausdorffMeasure p K≠0):
    ∃ (R:ℝ) (i:Index b) (v:List (Bits b)→ℝ),0<R ∧ 0<v [] ∧ (∀ w,0≤v w) ∧
    (∀ w,v w≤∑ a:Bits b,v (a::w)) ∧ (∀ w,v w≠0 → (cell K R i w).Nonempty) ∧
    ∀ w,v w≤(((b:ℝ)+1)*side R w.length)^p:=by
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
  have fin (w):M (cell K R i w)≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bd w)
  let v:=fun w=>(M (cell K R i w)).toReal
  refine ⟨R,i,v,pos,ENNReal.toReal_pos yes (fin _),fun _=>ENNReal.toReal_nonneg,cut M (cell K R i) (fun w=>le_of_eq (children K R i w)) fin,?_,?_⟩
  · intro w h;by_contra! nil;apply h;change (M (cell K R i w)).toReal=0;rw [nil,measure_empty,ENNReal.toReal_zero]
  · intro w;have out:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (bd w)
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg (by positivity) (side_pos pos _).le) _)] at out
#print axioms data
end ConditionalPowers.OriginalFrostmanRoot
