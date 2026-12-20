import ConditionalPowers.OriginalDustSource
import ConditionalPowers.IndependentSuffix
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalDustBlocks
open OriginalDustWords OriginalDustSource
def cell {n:ℕ} (w:Word n):Set Omega:=(wordAt n) ⁻¹' {w}
theorem readM (n:ℕ):Measurable (wordAt n):=by
  apply measurable_pi_lambda;intro i;simpa only [pref] using (measurable_pi_apply (n-1-i.val):Measurable (fun x:Omega=>x (n-1-i.val)))
theorem atom {n:ℕ} (w:Word n):cell w={x:Omega|∀ i:Fin n,x i=w i.rev}:=by
  ext x;constructor
  · intro h i;have eq:=congrFun (show wordAt n x=w from h) i.rev
    simpa only [pref,Fin.val_rev,show n-1-(n-(i.val+1))=i.val from by omega] using eq
  · intro h;change wordAt n x=w;funext i
    simpa only [pref,Fin.val_rev,Fin.rev_rev,show n-(i.val+1)=n-1-i.val from by omega] using h i.rev
theorem mass {n:ℕ} (w:Word n):ω (cell w)=((4:ℝ≥0∞)⁻¹)^n:=by
  let D:=fun i:ℕ=>if h:i<n then {w (Fin.rev ⟨i,h⟩)} else Set.univ
  have eq:cell w=(Finset.range n:Set ℕ).pi D:=by
    rw [atom];ext x;constructor
    · intro h i hi;have hi':i<n:=Finset.mem_range.mp hi;simpa [D,hi'] using h ⟨i,hi'⟩
    · intro h i;simpa [D,i.isLt] using h i (Finset.mem_range.mpr i.isLt)
  rw [eq,ω,Measure.infinitePi_pi _ (fun i hi=>by simp only [D,dif_pos (Finset.mem_range.mp hi)];exact measurableSet_singleton _)]
  have digits (a:Pair):η {a}=(4:ℝ≥0∞)⁻¹:=by simp [η,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,Pair,Bit]
  calc ∏ i ∈ Finset.range n,η (D i)=∏ _i ∈ Finset.range n,((4:ℝ≥0∞)⁻¹):=Finset.prod_congr rfl (fun i hi=>by simp [D,Finset.mem_range.mp hi,digits])
       _=_:=by simp
def drop (n:ℕ) (x:Omega):Omega:=fun j=>x (n+j)
theorem dropM (n:ℕ):Measurable (drop n):=measurable_pi_lambda _ fun j=>measurable_pi_apply (n+j)
theorem tailLaw {n:ℕ} (w:Word n):(cond ω (cell w)).map (drop n)=ω:=by
  have ne:ω (cell w)≠0:=by rw [mass];exact pow_ne_zero _ (by norm_num)
  rw [atom] at ne ⊢
  exact IndependentSuffix.iid_drop_conditioned η n (fun i=>w i.rev) ne
def place (t:ℝ) {n:ℕ} (w:Word n) (z:ℝ):ℝ:=(3*OriginalDustSource.score t w+z)/4^n
theorem placeM (t:ℝ) {n:ℕ} (w:Word n):Measurable (place t w):=by unfold place;fun_prop
theorem individual (t:ℝ) {n:ℕ} (w:Word n):(cond ω (cell w)).map (πₜ t)=(law t).map (place t w):=by
  have full:∀ᵐ x ∂cond ω (cell w),x∈cell w:=by
    have m:MeasurableSet (cell w):=(readM n) (measurableSet_singleton _)
    exact ae_restrict_mem m |> fun h=> (Measure.smul_absolutelyContinuous (μ:=ω.restrict (cell w)) (c:=(ω (cell w))⁻¹)).ae_le h
  have agree:πₜ t=ᵐ[cond ω (cell w)](place t w ∘ πₜ t) ∘ drop n:=by
    filter_upwards [full] with x hx
    change πₜ t x=(3*OriginalDustSource.score t w+πₜ t (drop n x))/4^n
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm,physical]
    rw [show wordAt n x=w from hx];rfl
  rw [Measure.map_congr agree,←Measure.map_map ((placeM t w).comp (cont t).measurable) (dropM n),tailLaw,law,Measure.map_map (placeM t w) (cont t).measurable]
theorem original (t:ℝ) (n:ℕ):law t=∑ w:Word n,((4:ℝ≥0∞)⁻¹)^n • (law t).map (place t w):=by
  have eq:=sum_meas_smul_cond_fiber (readM n) ω
  change ω.map (πₜ t)=_
  conv_lhs=>rw [←eq]
  rw [←Measure.sum_fintype,Measure.map_sum (cont t).measurable.aemeasurable,Measure.sum_fintype]
  apply Finset.sum_congr rfl;intro w _
  rw [Measure.map_smul];change ω (cell w) • _=_;rw [mass];congr 1;exact individual t w
#print axioms individual
#print axioms original
end ConditionalPowers.OriginalDustBlocks
