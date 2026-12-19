import ConditionalPowers.ActualBlockUpdate
import ConditionalPowers.TerminalWordDiameter
import ConditionalPowers.NormalizedCopies
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.LastNodePotential
open ActualBlockCenters ActualBlockUpdate ConditionalCenters NormalizedCopies
variable {X U I V:Type*} [MeasurableSpace X] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [MeasurableSpace I] [MeasurableSingletonClass I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem last_mean (μ:Measure X) [IsFiniteMeasure μ] (W:X→I) (hW:Measurable W)
    (T:X→U) (hT:Measurable T) (f:U→I) (hf:∀ x,f (T x)=W x)
    (Z:U→V) (c:I→V) (D:ℝ) (hz:∀ x,‖Z (T x)-c (W x)‖≤D) (u:U) (hu:μ.real (T ⁻¹' {u})≠0) :
    let θ:=ProbabilityTheory.cond μ (W ⁻¹' {f u})
    ‖Z u-total θ T Z‖≤2*D := by
  intro θ
  let C:=W ⁻¹' {f u}
  have hC:MeasurableSet C:=hW (measurableSet_singleton _)
  have hs:T ⁻¹' {u}⊆C:=fun x hx=>show W x=f u from (hf x).symm.trans (congrArg f hx)
  have hpos:μ C≠0:=by
    intro he;apply hu;rw [measureReal_def,measure_mono_null hs he,ENNReal.toReal_zero]
  letI:IsProbabilityMeasure θ:=ProbabilityTheory.cond_isProbabilityMeasure hpos
  have h₀:∀ v,θ.real (T ⁻¹' {v})≠0 → ‖Z v-c (f u)‖≤D:=by
    intro v hv;obtain ⟨x,hx,eq⟩:=terminal_witness μ C hC T v hv
    have hw':W x=f u:=hx
    simpa only [eq,hw'] using hz x
  have hsum:(∑ v,θ.real (T ⁻¹' {v}))=1:=by
    simpa only [Finset.coe_univ,Set.preimage_univ,probReal_univ] using sum_measureReal_preimage_singleton (μ:=θ) (f:=T) univ (fun _ _=>hT (measurableSet_singleton _))
  have hm:=barycenter_ball (fun v=>θ.real (T ⁻¹' {v})) Z (fun _=>measureReal_nonneg) hsum (c (f u)) D h₀
  have Hne:(T ⁻¹' {u}).Nonempty:=by by_contra! he;apply hu;simp [he]
  obtain ⟨x,hx⟩:=Hne
  have eq:T x=u:=hx
  have hc:‖Z u-c (f u)‖≤D:=by simpa only [←hf,eq] using hz x
  have H:=dist_triangle (Z u) (c (f u)) (total θ T Z)
  simp only [dist_eq_norm] at H;rw [norm_sub_rev (c (f u)) (total θ T Z)] at H
  change ‖total θ T Z-c (f u)‖≤D at hm
  linarith

/-- The terminal endpoint is paid *once*, so a prefactor may depend on
the already fixed copy count. This deterministic bound avoids using a
conditional subgaussian residual estimate at the last offset node. -/
theorem terminal_factor {q:ℕ} (hq:0<q) (z m:Fin q→V) (s D α:ℝ) (hs:0≤s) (hD:0≤D) (hα:0≤α)
    (h:∀ j,‖s • (z j-m j)‖≤D) (y:V) (hh:s*dist y ((sqrt (q:ℝ))⁻¹ • ∑ j,z j)≤1) :
    1≤exp (α*(1+(q:ℝ)*D)^2)*exp (-α*‖s • (y-(sqrt (q:ℝ))⁻¹ • ∑ j,m j)‖^2) := by
  let Q:=(sqrt (q:ℝ))⁻¹
  have hp:0≤Q:=by dsimp [Q];positivity
  have hQ:Q≤1:=by
    dsimp [Q];apply inv_le_one_of_one_le₀;exact Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  have hs':‖s • (Q • (∑ j,z j)-Q • (∑ j,m j))‖≤(q:ℝ)*D:=by
    rw [←smul_sub,smul_comm s Q,←sum_sub_distrib,smul_sum,norm_smul_of_nonneg hp]
    calc
      _ ≤ Q*(∑ j:Fin q,D):=mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _=>h j)) hp
      _ ≤ _:=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];exact mul_le_of_le_one_left (by positivity) hQ
  have eq:s • (y-Q • (∑ j,m j))=s • (y-Q • (∑ j,z j))+s • (Q • (∑ j,z j)-Q • (∑ j,m j)):=by rw [←smul_add];congr 1;abel
  have hy:‖s • (y-Q • (∑ j,z j))‖≤1:=by rw [norm_smul_of_nonneg hs];simpa only [dist_eq_norm,Q] using hh
  have hit:‖s • (y-Q • (∑ j,m j))‖≤1+(q:ℝ)*D:=by rw [eq];exact (norm_add_le _ _).trans (add_le_add hy hs')
  rw [←exp_add];apply one_le_exp;have he:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hit 2) hα;linarith
#print axioms last_mean
#print axioms terminal_factor
end ConditionalPowers.LastNodePotential
