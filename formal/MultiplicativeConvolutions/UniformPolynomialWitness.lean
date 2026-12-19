import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-! The first compactness step in the sublevel argument: polynomials
cannot vanish on a product of infinite supports. A compact family
whose members have this property admits a uniform threshold and a
uniform positive mass on which that threshold is exceeded. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformPolynomialWitness
open Set Metric MeasureTheory Filter Finset
open scoped ENNReal Topology

theorem polynomial_witness {I : Type*} (A : I→Set ℝ) (hA : ∀ i,(A i).Infinite)
    (P : MvPolynomial I ℝ) (hP : P≠0) :
    ∃ x∈Set.univ.pi A,MvPolynomial.eval x P≠0 := by
  by_contra! h
  apply hP
  apply MvPolynomial.funext_set A hA
  intro x hx
  simp [h x hx]

private theorem finite_pos_bound {ι T : Type*} [LinearOrder T] [Zero T] {one : T}
    (hOne : 0<one) (f : ι→T) (hf : ∀ i,0<f i) (F : Finset ι) :
    ∃ b : T,0<b ∧ ∀ i∈F,b≤f i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨one,hOne,by simp⟩
  | insert j S hj ih =>
      obtain ⟨b,hb,hB⟩ := ih
      refine ⟨min b (f j),lt_min hb (hf j),fun i hi=>?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hB _ hi)

theorem uniform_mass_above_threshold {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (K : Set P) (hK : IsCompact K) (F : P×X→ℝ)
    (hF : Continuous F) (hw : ∀ a∈K,∃ x∈μ.support,F (a,x)≠0) :
    ∃ t : ℝ,0<t ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ a∈K,p≤μ {x | t < |F (a,x)|} := by
  classical
  have witness (a : K) : ∃ (U : Set P) (V : Set X) (t : ℝ),
      IsOpen U ∧ (a:P)∈U ∧ 0<μ V ∧ 0<t ∧ ∀ b∈U,∀ y∈V,t < |F (b,y)| := by
    obtain ⟨x,hx,hfx⟩ := hw a a.2
    let t : ℝ := |F (a,x)|/2
    have ht : 0<t := half_pos (abs_pos.mpr hfx)
    have hO : IsOpen {z : P×X | t < |F z|} := isOpen_lt continuous_const hF.abs
    have hmem : (a.1,x)∈{z : P×X | t < |F z|} := by
      change |F (a,x)|/2 < |F (a,x)|
      linarith only [abs_pos.mpr hfx]
    obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hmem)
    refine ⟨Metric.ball a.1 r,Metric.ball x r,t,isOpen_ball,mem_ball_self hr,?_,ht,?_⟩
    · exact (Measure.mem_support_iff_forall _).mp hx _ (ball_mem_nhds x hr)
    · intro b hb y hy
      apply hrB
      simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using ⟨hb,hy⟩
  choose U V t hOpen ha hV ht hb using witness
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U hOpen (fun a h=>mem_iUnion.mpr ⟨⟨a,h⟩,ha _⟩)
  obtain ⟨δ,hδ,hδJ⟩ := finite_pos_bound (one:=(1:ℝ)) one_pos t ht J
  obtain ⟨p,hp,hpJ⟩ := finite_pos_bound (one:=(1:ℝ≥0∞)) one_pos (fun a=>μ (V a)) hV J
  refine ⟨δ,hδ,p,hp,fun a haK=>?_⟩
  obtain ⟨j,h⟩ := Set.mem_iUnion.mp (hJ haK)
  obtain ⟨hj,haU⟩ := Set.mem_iUnion.mp h
  exact (hpJ j hj).trans (measure_mono fun y hy=>lt_of_le_of_lt (hδJ j hj) (hb j a haU y hy))

variable {I P : Type*} [Fintype I] [PseudoMetricSpace P]

theorem product_support_point (μ : I→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (x : I→ℝ) (h : ∀ i,x i∈(μ i).support) : x∈(Measure.pi μ).support := by
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hU
  apply lt_of_lt_of_le ?_ (measure_mono hB)
  have eq : Metric.ball x r=Set.univ.pi (fun i=>Metric.ball (x i) r) := ball_pi _ hr
  rw [eq,Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ((Measure.mem_support_iff_forall _).mp (h i) _ (ball_mem_nhds _ hr)).ne'))

theorem uniform_polynomial_mass (μ : I→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (hμ : ∀ i,(μ i).support.Infinite)
    (K : Set P) (hK : IsCompact K) (Q : P→MvPolynomial I ℝ)
    (hQ : Continuous (fun a : P×(I→ℝ)=>MvPolynomial.eval a.2 (Q a.1)))
    (hnz : ∀ a∈K,Q a≠0) :
    ∃ t : ℝ,0<t ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ a∈K,p≤(Measure.pi μ) {x | t < |MvPolynomial.eval x (Q a)|} := by
  apply uniform_mass_above_threshold _ K hK _ hQ
  intro a ha
  obtain ⟨x,hx,hVal⟩ := polynomial_witness (fun i=>(μ i).support) hμ (Q a) (hnz a ha)
  exact ⟨x,product_support_point μ x (fun i=>hx i (Set.mem_univ _)),hVal⟩


end MultiplicativeConvolutions.UniformPolynomialWitness
