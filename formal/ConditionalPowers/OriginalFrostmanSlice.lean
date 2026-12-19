import ConditionalPowers.OriginalHeavyFrostman
import ConditionalPowers.OriginalFrostmanPieces
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalFrostmanSlice
open OriginalHeavyFrostman OriginalFrostmanPieces
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
omit [BorelSpace X] [SecondCountableTopology X] in
theorem light (μ:Measure X) (p:ℝ) {x:X} (hx:x∉heavy μ p):x∈⋃ n:ℕ,piece μ p (1/((n:ℝ)+1)):=by
  change ¬∀ δ:ℝ,0<δ → ∃ r:ℝ,0<r ∧ r<δ ∧ ENNReal.ofReal (r^p)<μ (ball x r) at hx
  push Not at hx
  obtain ⟨δ,hd,h⟩:=hx
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt hd
  refine mem_iUnion.mpr ⟨n,fun q hq hi=>?_⟩
  have cmp:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (h (q:ℝ) hq (hi.trans hn))
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hq.le _)] at cmp
/-- Obtain the exact all-centre probability test of the projection proof from a positive finite piece of Hausdorff measure of any larger exponent. No pre-existing exact-dimensional law or ball cap on the piece is required. -/
theorem extract {K:Set X} (mK:MeasurableSet K) {q p:ℝ≥0} (less:p<q)
    (pos:hausdorffMeasure (q:ℝ) K≠0) (fin:hausdorffMeasure (q:ℝ) K≠⊤):
    ∃ ν:Measure X,IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈K) ∧ ∃ C:ℝ,∀ x r,0<r → r≤1 → ν.real (ball x r)≤C*r^(p:ℝ):=by
  let μ:Measure X:=(hausdorffMeasure (q:ℝ)).restrict K
  letI:IsFiniteMeasure μ:=⟨by simpa [μ,Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr fin⟩
  have nH:(hausdorffMeasure (q:ℝ)) (heavy μ p)=0:=hausdorffMeasure_of_dimH_lt ((dimension μ p).trans_lt (ENNReal.coe_lt_coe.mpr less))
  have no:μ (heavy μ p)=0:=nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq nH)
  let A:=fun n:ℕ=>K∩piece μ p (1/((n:ℝ)+1))
  have sub:K⊆heavy μ p∪⋃ n,A n:=by
    intro x hx;by_cases z:x∈heavy μ p
    · exact Or.inl z
    · obtain ⟨n,hn⟩:=mem_iUnion.mp (light μ (p:ℝ) z);exact Or.inr (mem_iUnion.mpr ⟨n,hx,hn⟩)
  have exists':∃ n,μ (A n)≠0:=by
    by_contra! al
    have nil:μ K=0:=nonpos_iff_eq_zero.mp ((measure_mono sub).trans ((measure_union_le (μ:=μ) (heavy μ p) (⋃ n,A n)).trans_eq (by simp [no,measure_iUnion_null al])))
    exact pos (by simpa [μ,Measure.restrict_apply mK] using nil)
  obtain ⟨n,hn⟩:=exists'
  exact probability μ K mK p.2 (by positivity : 0<1/((n:ℝ)+1)) hn
/-- Separates the only descriptive-set step from the entire Frostman test on Borel sets. -/
theorem borel (d:ℕ) (slice:∀ B:Set X,MeasurableSet B → (d:ℝ≥0∞)<dimH B →
    ∃ (q:ℝ≥0) (K:Set X),(d:ℝ≥0)<q ∧ K⊆B ∧ MeasurableSet K ∧ hausdorffMeasure (q:ℝ) K≠0 ∧ hausdorffMeasure (q:ℝ) K≠⊤):
    ∀ B:Set X,MeasurableSet B → (d:ℝ≥0∞)<dimH B → ∃ ν:Measure X,IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν,x∈B) ∧
    ∃ C γ:ℝ,0<γ ∧ ∀ x r,0<r → r≤1 → ν.real (ball x r)≤C*r^((d:ℝ)+γ):=by
  intro B mB hd
  obtain ⟨q,K,dq,sub,mK,nonzero,fin⟩:=slice B mB hd
  obtain ⟨p,dp,pq⟩:=exists_between dq
  obtain ⟨ν,prob,car,C,cap⟩:=extract mK pq nonzero fin
  have le:(d:ℝ)<(p:ℝ):=by exact_mod_cast dp
  exact ⟨ν,prob,car.mono (fun _ hi=>sub hi),C,(p:ℝ)-d,sub_pos.mpr le,by simpa using cap⟩
#print axioms extract
#print axioms borel
end ConditionalPowers.OriginalFrostmanSlice
