import ConditionalPowers.OriginalCantorCoding
import ConditionalPowers.OriginalFrostmanDyadic
import ConditionalPowers.OriginalSymbolicCylinders
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology Metric
namespace ConditionalPowers.OriginalDyadicDecode
open OriginalCantorCoding OriginalFrostmanDyadic OriginalSymbolicCylinders TubeGridLabels
def tail {b:ℕ} (x:ℕ→Bits b) (j:Fin b) (n:ℕ):ℕ→Fin 2:=fun l=>x (n+l) j
def decode {b:ℕ} (i:Index b) (R:ℝ) (x:ℕ→Bits b):E b:=WithLp.toLp 2 (fun j=>R*((i j:ℝ)+code (1/2) (tail x j 0)))
theorem continuous {b:ℕ} (i:Index b) (R:ℝ):Continuous (decode i R):=by
  apply (EuclideanSpace.equiv (Fin b) ℝ).symm.continuous.comp
  apply continuous_pi;intro j
  exact continuous_const.mul (continuous_const.add ((OriginalCantorCoding.continuous (by norm_num) (by norm_num : (1/2:ℝ)<1)).comp (continuous_pi (fun l=>(continuous_apply j).comp (continuous_apply (0+l))))))
theorem coordinate {b:ℕ} (i:Index b) (R:ℝ) (x:ℕ→Bits b) (j:Fin b) (n:ℕ):
    decode i R x j=side R n*((key i (pref x n) j:ℝ)+code (1/2) (tail x j n)):=by
  induction n with
  | zero=>simp [decode,side,key,pref]
  | succ n ih=>
    have recur:=OriginalCantorCoding.recur (by norm_num) (by norm_num : (1/2:ℝ)<1) (tail x j n)
    have sh:shift (tail x j n)=tail x j (n+1):=by funext l;exact congrArg (fun z:ℕ=>x z j) (show n+(l+1)=n+1+l by omega)
    rw [sh] at recur;rw [ih,recur]
    simp [side,pref,key,next,tail,digit];ring
theorem between {b:ℕ} (i:Index b) {R:ℝ} (pos:0<R) (x:ℕ→Bits b) (j:Fin b) (w:List (Bits b)) (h:x∈cyl w):
    (key i w j:ℝ)*side R w.length≤decode i R x j ∧ decode i R x j≤((key i w j:ℝ)+1)*side R w.length:=by
  have eq:=coordinate i R x j w.length;rw [(member _ _).mp h] at eq
  obtain ⟨l,u⟩:=OriginalCantorCoding.bounds (by norm_num) (by norm_num : (1/2:ℝ)<1) (tail x j w.length)
  have t:=(side_pos pos w.length).le
  constructor <;> nlinarith [mul_nonneg l t,mul_nonneg (sub_nonneg.mpr u) t]
def path {b:ℕ} (R:ℝ) (x:E b) (n:ℕ):Bits b:=(grid_step x R n).choose
theorem tags {b:ℕ} (R:ℝ) (x:E b) (n:ℕ):key (tag R x) (pref (path R x) n)=tag (side R n) x:=by
  induction n with
  | zero=>simp [side,key,pref]
  | succ n ih=>simp only [pref,key,ih];exact (grid_step x R n).choose_spec.symm
theorem inverse {b:ℕ} {R:ℝ} (pos:0<R) (x:E b):decode (tag R x) R (path R x)=x:=by
  ext j
  have absbound (n:ℕ):|decode (tag R x) R (path R x) j-x j|≤side R n:=by
    let w:=pref (path R x) n
    have h: path R x∈cyl w:=(member _ _).mpr (by simp [w])
    obtain ⟨lo,hi⟩:=between (tag R x) pos _ j w h
    simp only [w,pref_length,tags] at lo hi
    let s:=side R n;have sp:0<s:=side_pos pos _
    have jl:(tag s x j:ℝ)≤x j/s:=Int.floor_le _
    have ju:x j/s<(tag s x j:ℝ)+1:=Int.lt_floor_add_one _
    have a:=(le_div_iff₀ sp).mp jl;have b:=(div_lt_iff₀ sp).mp ju
    apply abs_le.mpr;constructor <;> dsimp [s] at * <;> nlinarith
  have lim:Tendsto (side R) atTop (𝓝 0):=by change Tendsto (fun n:ℕ=>R*(1/2:ℝ)^n) atTop (𝓝 0);simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).const_mul R)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto lim (Eventually.of_forall absbound)) (abs_nonneg _)))
#print axioms inverse
end ConditionalPowers.OriginalDyadicDecode
