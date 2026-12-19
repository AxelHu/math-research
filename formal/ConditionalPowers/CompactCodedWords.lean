import ConditionalPowers.CodedStopDiameter
import ConditionalPowers.FirstGoodCylinders
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
noncomputable section
open Filter TopologicalSpace Topology Set Metric
open scoped NNReal
namespace ConditionalPowers.CompactCodedWords
open TransferStops FirstGoodCylinders OrdinaryStop CodedStopDiameter
variable {A E : Type*} [TopologicalSpace A] [DiscreteTopology A] [PseudoMetricSpace E]

theorem continuous_code (d : A→ℝ) (code : (ℕ→A)→E) (D b : ℝ) (hD : 0≤D) (hb : 0<b)
    (hd : ∀ a,b≤d a) (hdiam : ∀ x y,dist (code x) (code y)≤D)
    (hstep : ∀ x y : ℕ→A,x 0=y 0 → dist (code x) (code y) ≤
      Real.exp (-d (x 0))*dist (code (fun j=>x (j+1))) (code (fun j=>y (j+1)))) :
    Continuous code := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ=>D*Real.exp (-((n:ℝ)*b))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hb)).const_mul D
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  have hp : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, y (j:ℕ)=x j := by
    rw [Filter.eventually_all]
    intro j
    change (fun y : ℕ→A => y (j:ℕ)) ⁻¹' {x (j:ℕ)} ∈ 𝓝 x
    exact ((isOpen_discrete ({x (j:ℕ)} : Set A)).preimage (continuous_apply (j:ℕ))).mem_nhds rfl
  filter_upwards [hp] with y hy
  have h := prefix_diameter d code D hdiam hstep n y x (fun j hj=>hy ⟨j,hj⟩)
  exact h.trans_lt ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (elapsed_lower d y n b hd))) hD).trans_lt hn)

variable {I : Type*} [Fintype I] {B : I→Type*} [∀ i,Fintype (B i)]
  [∀ i,TopologicalSpace (B i)] [∀ i,DiscreteTopology (B i)]
  {T : I→Type*} [∀ i,MetricSpace (T i)] {X : Type*} [MetricSpace X]

omit [Fintype I] in
theorem compact_word (v : Rect B) : IsCompact (rectangle v) := by
  have he : rectangle v = ⋂ i, ⋂ j : Fin (v i).length,
      (fun x : Addr B=>x i (j:ℕ)) ⁻¹' {(v i).get j} := by ext x;simp [rectangle]
  rw [he]
  apply IsClosed.isCompact
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_singleton.preimage ((continuous_apply (j:ℕ)).comp (continuous_apply i))

/-- Compactness of an actual full word cylinder puts a single finite Lipschitz
constant on the analytic readout there. No derivative estimate on the domain
outside the chosen rectangle is needed. -/
theorem diameter (d : ∀ i,B i→ℝ) (code : ∀ i,(ℕ→B i)→T i)
    (D b : ℝ) (hD : 0≤D) (hb : 0<b) (hd : ∀ i a,b≤d i a)
    (hdiam : ∀ i x y,dist (code i x) (code i y)≤D)
    (hstep : ∀ i (x y : ℕ→B i),x 0=y 0 → dist (code i x) (code i y) ≤
      Real.exp (-d i (x 0))*dist (code i (fun j=>x (j+1))) (code i (fun j=>y (j+1))))
    (G : (∀ i,T i)→X) (O : Set (∀ i,T i)) (hG : LocallyLipschitzOn O G)
    (v : Rect B) (hv : rectangle v ⊆ (fun x : Addr B => fun i=>code i (x i)) ⁻¹' O) :
    ∃ C:ℝ, 0≤C ∧ ∀ (t:ℝ) (N:I→ℕ) (hN : ∀ i x,t≤elapsed (d i) x (N i)) (pad : ∀ i,B i),
      ∀ x∈rectangle v, ∀ y∈rectangle v, read d (fun _=>t) N hN pad x=read d (fun _=>t) N hN pad y →
      dist (G (fun i=>code i (x i))) (G (fun i=>code i (y i))) ≤ C*Real.exp (-t) := by
  let E (x : Addr B) := fun i=>code i (x i)
  have hE : Continuous E := continuous_pi fun i =>
    (continuous_code (d i) (code i) D b hD hb (hd i) (hdiam i) (hstep i)).comp (continuous_apply i)
  have hc : IsCompact (E '' rectangle v) := (compact_word v).image hE
  have hl := hG.mono (show E '' rectangle v ⊆ O from image_subset_iff.mpr hv)
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hc
  refine ⟨(L:ℝ)*D,mul_nonneg L.property hD,?_⟩
  intro t N hN pad x hx y hy he
  have h0 : dist (E x) (E y) ≤ D*Real.exp (-t) :=
    (dist_pi_le_iff (mul_nonneg hD (Real.exp_nonneg _))).mpr fun i=>
       stopped (d i) (code i) D hD (hdiam i) (hstep i) t (N i) (hN i) (pad i) (x i) (y i) (congrFun he i)
  exact (hL.dist_le_mul _ (mem_image_of_mem E hx) _ (mem_image_of_mem E hy)).trans
    ((mul_le_mul_of_nonneg_left h0 L.property).trans_eq (mul_assoc _ _ _).symm)

#print axioms diameter
end ConditionalPowers.CompactCodedWords
