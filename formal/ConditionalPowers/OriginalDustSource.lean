import ConditionalPowers.OriginalDustWords
import ConditionalPowers.OriginalCantorSource
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalDustSource
open OriginalDustWords OriginalCantorCoding
abbrev Omega:=ℕ→Pair
def πₜ (t:ℝ) (x:Omega):ℝ:=code (1/4) (fun i=>(x i).1)+t*code (1/4) (fun i=>(x i).2)
def K (t:ℝ):Set ℝ:=range (πₜ t)
def η:Measure Pair:=(PMF.uniformOfFintype Pair).toMeasure
instance:IsProbabilityMeasure η:=by dsimp [η];infer_instance
def ω:Measure Omega:=Measure.infinitePi (fun _:ℕ=>η)
instance:IsProbabilityMeasure ω:=by dsimp [ω];infer_instance
def law (t:ℝ):Measure ℝ:=ω.map (πₜ t)
theorem cont (t:ℝ):Continuous (πₜ t):=by
  have c:=OriginalCantorCoding.continuous (by norm_num:0≤(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1)
  exact (c.comp (continuous_pi fun i=>continuous_fst.comp (continuous_apply i))).add (continuous_const.mul (c.comp (continuous_pi fun i=>continuous_snd.comp (continuous_apply i))))
instance (t:ℝ):IsProbabilityMeasure (law t):=Measure.isProbabilityMeasure_map (cont t).measurable.aemeasurable
theorem compact (t:ℝ):IsCompact (K t):=isCompact_range (cont t)
theorem carried (t:ℝ):∀ᵐ z ∂law t,z∈K t:=ae_map_mem_range _ (compact t).measurableSet _
theorem bounds {t:ℝ} (ht:0≤t) (x:Omega):0≤πₜ t x ∧ πₜ t x≤1+t:=by
  have B:=OriginalCantorCoding.bounds (by norm_num:0≤(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1)
  obtain ⟨a,b⟩:=B (fun i=>(x i).1);obtain ⟨c,d⟩:=B (fun i=>(x i).2)
  dsimp only [πₜ];constructor <;>nlinarith [mul_nonneg ht c,mul_le_mul_of_nonneg_left d ht]
theorem move (t s:ℝ) (x:Omega):|πₜ t x-πₜ s x|≤|t-s|:=by
  have B:=OriginalCantorCoding.bounds (by norm_num:0≤(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1) (fun i=>(x i).2)
  rw [show πₜ t x-πₜ s x=(t-s)*code (1/4) (fun i=>(x i).2) by unfold πₜ;ring,abs_mul,abs_of_nonneg B.1]
  simpa using mul_le_mul_of_nonneg_left B.2 (abs_nonneg (t-s))
def wordAt : (n:ℕ)→Omega→Word n
  | 0,_=>Fin.elim0
  | n+1,x=>Fin.cons (x n) (wordAt n x)
theorem pref {n:ℕ} (x:Omega) (i:Fin n):wordAt n x i=x (n-1-i.val):=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>refine Fin.cases (by simp [wordAt]) (fun j=>?_) i;simp only [wordAt,Fin.cons_succ,ih,Fin.val_succ];congr 1;omega
def score (t:ℝ) {n:ℕ} (w:Word n):ℝ:=(X w:ℝ)+t*(Y w:ℝ)
theorem score_step (t:ℝ) {n:ℕ} (a:Pair) (w:Word n):
    score t (Fin.cons a w)=((a.1.val:ℝ)+t*a.2.val)+4*score t w:=by
  simp only [score,X,Y,data,Fin.cons_zero,Fin.cons_succ];push_cast;ring
theorem physical (t:ℝ) (x:Omega) (n:ℕ):
    4^n*πₜ t x=3*score t (wordAt n x)+πₜ t (fun j=>x (n+j)):=by
  induction n with
  | zero=>simp [score,X,Y,data]
  | succ n ih=>
    have c:=OriginalCantorCoding.recur (by norm_num:0≤(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1)
    have one:4*πₜ t (fun j=>x (n+j))=3*((x n).1.val+t*(x n).2.val)+πₜ t (fun j=>x ((n+1)+j)):=by
      have a:OriginalCantorCoding.shift (fun j=>(x (n+j)).1)=fun j=>(x ((n+1)+j)).1:=by funext j;change (x (n+(j+1))).1=_;rw [show n+(j+1)=n+1+j by omega]
      have b:OriginalCantorCoding.shift (fun j=>(x (n+j)).2)=fun j=>(x ((n+1)+j)).2:=by funext j;change (x (n+(j+1))).2=_;rw [show n+(j+1)=n+1+j by omega]
      unfold πₜ;rw [c (fun j=>(x (n+j)).1),c (fun j=>(x (n+j)).2),a,b];simp only [digit,Nat.add_zero];ring
    rw [pow_succ,mul_right_comm,ih,wordAt,score_step];linarith
#print axioms physical
end ConditionalPowers.OriginalDustSource
