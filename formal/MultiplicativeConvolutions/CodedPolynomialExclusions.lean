import MultiplicativeConvolutions.UniformCylinderWitness
import MultiplicativeConvolutions.CodedCylinderDiameters
import MultiplicativeConvolutions.IndependentStoppedTails
import MultiplicativeConvolutions.PolynomialPerturbation

/-! A normalized Taylor polynomial on the actual centered coded laws
can exclude a uniform positive probability using only a fixed number
of fresh input letters per arm. The exclusion is a finite union of
whole product cylinders and has a uniform pointwise gap on all of them. -/
noncomputable section
namespace MultiplicativeConvolutions.CodedPolynomialExclusions
open Finset Set Metric MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.UniformCylinderWitness
open MultiplicativeConvolutions.PolynomialPerturbation
open scoped ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : ℕ}

def centeredCode {E : Set ℝ} (C : CodingData E m) (x : ℕ→Fin m) : ℝ :=
  C.code x-C.center

theorem centeredCode_measurable {E : Set ℝ} (C : CodingData E m) :
    Measurable (centeredCode C) := C.code_measurable.sub_const C.center

def centeredLaw {E : Set ℝ} (C : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    Measure ℝ := (law μ).map (centeredCode C)

instance {E : Set ℝ} (C : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (centeredLaw C μ) :=
  Measure.isProbabilityMeasure_map (centeredCode_measurable C).aemeasurable

def jointCode (E : I→Set ℝ) (C : ∀ i,CodingData (E i) m) (x : I→ℕ→Fin m) : I→ℝ :=
  fun i=>centeredCode (C i) (x i)

omit [Fintype I] in
theorem jointCode_measurable (E : I→Set ℝ) (C : ∀ i,CodingData (E i) m) :
    Measurable (jointCode E C) :=
  measurable_pi_lambda _ (fun i=>(centeredCode_measurable (C i)).comp (measurable_pi_apply i))

theorem jointCode_map (E : I→Set ℝ) (C : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.pi (fun i=>law (μ i))).map (jointCode E C)=Measure.pi (fun i=>centeredLaw (C i) (μ i)) := by
  letI (i : I) : IsProbabilityMeasure ((law (μ i)).map (centeredCode (C i))) := inferInstanceAs
    (IsProbabilityMeasure (centeredLaw (C i) (μ i)))
  exact Measure.pi_map_pi (fun i=>(centeredCode_measurable (C i)).aemeasurable)

def jointCell {n : ℕ} (w : I→Fin n→Fin m) : Set (I→ℕ→Fin m) :=
  Set.univ.pi (fun i=>cell (w i))

omit [Fintype I] in
theorem jointCell_cover (n : ℕ) (x : I→ℕ→Fin m) :
    ∃ w : I→Fin n→Fin m,x∈jointCell w :=
  ⟨fun i j=>x i j,fun _ _=>(mem_cell_iff _ _).mpr (fun _=>rfl)⟩

omit [Fintype I] in
theorem jointCell_shared_prefix {n : ℕ} (w : I→Fin n→Fin m)
    {x y : I→ℕ→Fin m} (hx : x∈jointCell w) (hy : y∈jointCell w) :
    ∀ j i,i<n → x j i=y j i := by
  intro j i hi
  exact ((mem_cell_iff _ _).mp (hx j (Set.mem_univ j)) ⟨i,hi⟩).trans
    ((mem_cell_iff _ _).mp (hy j (Set.mem_univ j)) ⟨i,hi⟩).symm

theorem uniform_fixed_depth_polynomial_exclusions
    (E : I→Set ℝ) (C : ∀ i,CodingData (E i) m) (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (C i) (μ i)).support.Infinite) (d : J→I→₀ℕ) (hd : Function.Injective d) :
    ∃ n : ℕ,∃ t : ℝ,0<t ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ c : J→ℝ,‖c‖=1 → ∃ G : Finset (I→Fin n→Fin m),
        p≤(Measure.pi (fun i=>law (μ i))) (⋃ j∈G,jointCell j) ∧
        ∀ w∈G,∀ x∈jointCell w,t < |MvPolynomial.eval (jointCode E C x) (poly d c)| := by
  classical
  let K := Metric.sphere (0:J→ℝ) 1
  let L := Set.univ.pi (fun i=>(fun x=>x-(C i).center) '' E i)
  let P := Measure.pi (fun i=>law (μ i))
  let Q : (J→ℝ)×(I→ℝ)→ℝ := fun a=>MvPolynomial.eval a.2 (poly d a.1)
  let code := jointCode E C
  have hL : IsCompact L := isCompact_univ_pi
    (fun i=>(C i).compact.image (continuous_id.sub continuous_const))
  have hcL (x : I→ℕ→Fin m) : code x∈L :=
    fun i _=>⟨_,(C i).code_mem (x i),rfl⟩
  obtain ⟨δ,hδ,p,hp,H⟩ := uniform_unit_polynomial_mass (fun i=>centeredLaw (C i) (μ i)) hμ d hd
  let t := δ/2
  have ht : 0<t := half_pos hδ
  have hLarge (c : J→ℝ) (hc : c∈K) : p≤P {x | 2*t < |Q (c,code x)|} := by
    have hc₁ := mem_sphere_zero_iff_norm.mp hc
    have hm : MeasurableSet {x : I→ℝ | δ < |Q (c,x)|} :=
      (isOpen_lt continuous_const (((continuous_poly_eval d).comp (continuous_const.prodMk continuous_id)).abs)).measurableSet
    have Hc := H c hc₁
    rw [←jointCode_map E C μ,Measure.map_apply (jointCode_measurable E C) hm] at Hc
    have Eq : 2*t=δ := by dsimp [t]; ring
    rw [Eq]
    exact Hc
  obtain ⟨ε,hε,hGood⟩ := good_cylinder_enlargement P K L (isCompact_sphere _ _) hL Q
    (continuous_poly_eval d) code hcL ht hLarge
  obtain ⟨n,hn⟩ := product_prefix_depth E C hε
  refine ⟨n,t,ht,p,hp,fun c hc=>?_⟩
  have Hcover : ∀ x,∃ w∈(Finset.univ : Finset (I→Fin n→Fin m)),x∈jointCell w := by
    intro x
    obtain ⟨w,hw⟩ := jointCell_cover n x
    exact ⟨w,Finset.mem_univ _,hw⟩
  have Hsmall : ∀ w∈(Finset.univ : Finset (I→Fin n→Fin m)),∀ x∈jointCell w,∀ y∈jointCell w,
      dist (code x) (code y)<ε := fun w _ x hx y hy=>hn n le_rfl x y (jointCell_shared_prefix w hx hy)
  obtain ⟨G,_,hG,hBelow⟩ := hGood (Finset.univ : Finset (I→Fin n→Fin m)) (jointCell (n:=n)) Hcover Hsmall c (mem_sphere_zero_iff_norm.mpr hc)
  exact ⟨G,hG,fun w hw x hx=>hBelow (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,hx⟩⟩)⟩


end MultiplicativeConvolutions.CodedPolynomialExclusions
