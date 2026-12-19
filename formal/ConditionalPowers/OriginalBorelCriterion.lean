import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalBorelCriterion
variable {P:Type*} [MeasurableSpace P]
/-- Measurability with the real gain and unrestricted multiplicative
constant of the original test. Only the equivalent cofinal witnesses are
countable; no uniform gain over different parameters is assumed. -/
theorem test (cost:ℕ→ℚ→P→ℝ≥0∞) (meas:∀ n u,Measurable (cost n u)) (ok:Finset ℚ→Prop):
    MeasurableSet {a:P | ∃ (c:ℝ) (C:ℝ≥0) (U:Finset ℚ),0<c ∧ ok U ∧ ∀ᶠ n:ℕ in atTop,∃ u∈U,
       cost n u a≤(C:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)}:=by
  classical
  let B (l m n:ℕ) (U:Finset ℚ):Set P:=⋃ u∈U,{a:P | cost n u a≤(m:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-(1/((l:ℝ)+1)))}
  have mb (l m n:ℕ) (U:Finset ℚ):MeasurableSet (B l m n U):=MeasurableSet.iUnion fun u=>MeasurableSet.iUnion fun _=>measurableSet_le (meas n u) measurable_const
  let G:=⋃ (l:ℕ) (m:ℕ) (N:ℕ) (U:{v:Finset ℚ // ok v}), ⋂ (n:ℕ) (_:N≤n),B l m n U.val
  have mg:MeasurableSet G:=MeasurableSet.iUnion fun l=>MeasurableSet.iUnion fun m=>MeasurableSet.iUnion fun N=>MeasurableSet.iUnion fun U=>MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=>mb l m n U.val
  suffices eq:{a:P | ∃ (c:ℝ) (C:ℝ≥0) (U:Finset ℚ),0<c ∧ ok U ∧ ∀ᶠ n:ℕ in atTop,∃ u∈U,
       cost n u a≤(C:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)}=G by rwa [eq]
  ext a;constructor
  · rintro ⟨c,C,U,hc,hu,freq⟩
    obtain ⟨l,hl⟩:=exists_nat_one_div_lt hc
    obtain ⟨m,hm⟩:=exists_nat_ge C
    obtain ⟨N,hn⟩:=eventually_atTop.mp freq
    simp only [G,mem_iUnion,mem_iInter]
    refine ⟨l,m,N,⟨U,hu⟩,?_⟩;intro n hn'
    obtain ⟨u,hU,hb⟩:=hn n hn'
    apply mem_iUnion₂.mpr;refine ⟨u,hU,hb.trans (mul_le_mul' ?_ ?_)⟩
    · exact_mod_cast hm
    · exact ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (neg_le_neg hl.le)
  · simp only [G,mem_iUnion,mem_iInter];rintro ⟨l,m,N,U,all⟩
    refine ⟨1/((l:ℝ)+1),m,U.val,by positivity,U.property,eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn;obtain ⟨u,hu,hb⟩:=mem_iUnion₂.mp (all n hn)
    exact ⟨u,hu,by simpa using hb⟩
/-- The set of parameters where successful rectangles do not cover a.e.
source addresses is measurable, not an assumed analytic exceptional set. -/
theorem cover {ι X:Type*} [Countable ι] [MeasurableSpace X] (μ:Measure X) [SFinite μ]
    (R:ι→Set X) (mr:∀ i,MeasurableSet (R i)) (G:ι→Set P) (mg:∀ i,MeasurableSet (G i)):
    MeasurableSet {a:P|¬∀ᵐ x ∂μ,∃ i,a∈G i ∧ x∈R i}:=by
  let H:Set (P×X):=⋃ i,G i ×ˢ R i
  have mh:MeasurableSet H:=MeasurableSet.iUnion fun i=>(mg i).prod (mr i)
  change MeasurableSet ({a:P|∀ᵐ x ∂μ,∃ i,a∈G i ∧ x∈R i}ᶜ)
  apply MeasurableSet.compl
  have eq:{a:P|∀ᵐ x ∂μ,∃ i,a∈G i ∧ x∈R i}={a:P|μ ((Prod.mk a) ⁻¹' Hᶜ)=0}:=by
    ext a;simp only [mem_setOf_eq,ae_iff]
    have eq' : {x:X|¬∃ i,a∈G i ∧ x∈R i}=Prod.mk a ⁻¹' Hᶜ:=by ext x;simp [H]
    rw [eq']
  rw [eq];exact measurableSet_eq_fun (measurable_measure_prodMk_left mh.compl) measurable_const
#print axioms test
#print axioms cover
end ConditionalPowers.OriginalBorelCriterion
