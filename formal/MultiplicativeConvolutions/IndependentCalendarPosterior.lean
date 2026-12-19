import MultiplicativeConvolutions.FiniteCalendarFiberKernel
import Mathlib.Probability.Kernel.CondDistrib

/-! Disintegration for an arbitrary family of independent finite
alphabets, with different weights, label maps and alphabets: the
realized full calendar leaves independent fiber measures at all
coordinates simultaneously. -/
noncomputable section
namespace MultiplicativeConvolutions.IndependentCalendarPosterior

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.MeasurableFiniteAlphabetProduct
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open scoped Classical ENNReal BigOperators ProbabilityTheory
variable {J : Type*} {A L : J→Type*}
  [∀ j,MeasurableSpace (A j)] [∀ j,MeasurableSpace (L j)]
  [∀ j,MeasurableSingletonClass (A j)] [∀ j,MeasurableSingletonClass (L j)]
  [∀ j,Fintype (A j)] [∀ j,Fintype (L j)]

variable (μ : ∀ j,Measure (A j)) [∀ j,IsProbabilityMeasure (μ j)]
  (g : ∀ j,A j→L j)

def priorLabels : Measure (∀ j,L j) := by
  letI (j : J) : IsProbabilityMeasure ((μ j).map (g j)) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  exact Measure.infinitePi fun j=>(μ j).map (g j)

instance priorLabels_probability : IsProbabilityMeasure (priorLabels μ g) := by
  unfold priorLabels
  letI (j : J) : IsProbabilityMeasure ((μ j).map (g j)) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  infer_instance

def productPosterior : Kernel (∀ j,L j) (∀ j,A j) :=
  infiniteProductKernel fun j=>Kernel.comap (atomKernel (μ j) (g j)) (fun c=>c j) (measurable_pi_apply j)

instance productPosterior_markov : IsMarkovKernel (productPosterior μ g) :=
  inferInstanceAs (IsMarkovKernel (infiniteProductKernel _))

def jointCoord (j : J) : Measure (L j×A j) := (μ j).map fun a=>(g j a,a)

instance jointCoord_probability (j : J) : IsProbabilityMeasure (jointCoord μ g j) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

def zipEquiv : ((∀ j,L j)×(∀ j,A j)) ≃ᵐ (∀ j,L j×A j) where
  toEquiv := (Equiv.arrowProdEquivProdArrow J L A).symm
  measurable_toFun := measurable_pi_lambda _ fun i=>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun := (measurable_pi_lambda _ fun i=>(measurable_pi_apply i).fst).prodMk
    (measurable_pi_lambda _ fun i=>(measurable_pi_apply i).snd)

theorem zip_equilibrium :
    ((priorLabels μ g) ⊗ₘ (productPosterior μ g)).map (zipEquiv (A:=A) (L:=L)) =
      Measure.infinitePi (jointCoord μ g) := by
  symm
  apply (Measure.isProjectiveLimit_infinitePi (jointCoord μ g)).unique
  intro S
  apply Measure.ext_of_singleton
  intro w
  let CL : Set (∀ j,L j) := cylinder S {(fun j : S=>(w j).1)}
  let CA : Set (∀ j,A j) := cylinder S {(fun j : S=>(w j).2)}
  have hCL : MeasurableSet CL := (measurableSet_singleton _).cylinder _
  have hCA : MeasurableSet CA := (measurableSet_singleton _).cylinder _
  have he : (zipEquiv (A:=A) (L:=L)) ⁻¹' (cylinder S {w})=CL ×ˢ CA := by
    ext z
    simp only [cylinder,Set.mem_preimage,Set.mem_singleton_iff,mem_prod,CL,CA]
    constructor
    · intro h
      exact ⟨funext fun j=>congrArg Prod.fst (congrFun h j),
        funext fun j=>congrArg Prod.snd (congrFun h j)⟩
    · rintro ⟨h1,h2⟩
      exact funext fun j=>Prod.ext (congrFun h1 j) (congrFun h2 j)
  let Q := ((priorLabels μ g) ⊗ₘ (productPosterior μ g)).map (zipEquiv (A:=A) (L:=L))
  change (Q.map (S.restrict : (∀ j,L j×A j)→(∀ j:S,L j.val×A j.val))) {w}=
    (Measure.pi (fun j:S=>jointCoord μ g j.val)) {w}
  have hR : Measurable (S.restrict : (∀ j,L j×A j)→(∀ j:S,L j.val×A j.val)) :=
    measurable_pi_lambda _ fun j=>measurable_pi_apply j.val
  rw [Measure.map_apply hR (measurableSet_singleton _)]
  change Q (cylinder S {w})=_
  have hW : MeasurableSet (cylinder (α:=fun j=>L j×A j) S {w}) := (measurableSet_singleton w).cylinder S
  dsimp only [Q]
  rw [Measure.map_apply (zipEquiv (A:=A) (L:=L)).measurable hW,
    he,Measure.compProd_apply_prod hCL hCA]
  have hf (c : ∀ j,L j) (hc : c∈CL) :
      productPosterior μ g c CA=∏ j : S,atomKernel (μ j.val) (g j.val) (w j).1 {(w j).2} := by
    have H : (fun j : S=>c j)=(fun j=>(w j).1) := hc
    change (Measure.infinitePi (fun j=>atomKernel (μ j) (g j) (c j))) (cylinder S {fun j=>(w j).2})=_
    rw [Measure.infinitePi_cylinder _ (measurableSet_singleton _),Measure.pi_singleton]
    exact Finset.prod_congr rfl fun j _=>by rw [congrFun H j]
  rw [setLIntegral_congr_fun hCL hf,lintegral_const,Measure.restrict_apply_univ]
  have hLbl : priorLabels μ g CL=∏ j : S,((μ j.val).map (g j.val)) {(w j).1} := by
    letI (j : J) : IsProbabilityMeasure ((μ j).map (g j)) :=
      Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
    change (Measure.infinitePi (fun j=>(μ j).map (g j))) (cylinder S {fun j=>(w j).1})=_
    rw [Measure.infinitePi_cylinder _ (measurableSet_singleton _),Measure.pi_singleton]
  rw [hLbl,Measure.pi_singleton,mul_comm,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _=>atom_joint_mass (μ j.val) (g j.val) (w j).2 (w j).1

omit [∀ j,MeasurableSingletonClass (L j)] [∀ j,Fintype (L j)] in
theorem priorLabels_eq_map :
    (Measure.infinitePi μ).map (fun x j=>g j (x j))=priorLabels μ g :=
  Measure.infinitePi_map_pi μ (fun _=>measurable_of_countable _)

theorem actual_product_disintegration :
    (Measure.infinitePi μ).map (fun x => ((fun j=>g j (x j)),x)) =
      (priorLabels μ g) ⊗ₘ (productPosterior μ g) := by
  apply (zipEquiv (A:=A) (L:=L)).measurableEmbedding.map_injective
  rw [zip_equilibrium]
  have hlabel : Measurable (fun x : (∀ j,A j) => fun j=>g j (x j)) :=
    measurable_pi_lambda _ fun j=>(measurable_of_countable (g j)).comp (measurable_pi_apply j)
  have hmap : Measurable (fun x : (∀ j,A j) => ((fun j=>g j (x j)),x)) :=
    hlabel.prodMk measurable_id
  rw [Measure.map_map (zipEquiv (A:=A) (L:=L)).measurable hmap]
  change (Measure.infinitePi μ).map (fun (x : ∀ j,A j) j=>(g j (x j),x j)) = _
  exact Measure.infinitePi_map_pi μ fun j=>measurable_of_countable (fun a=>(g j a,a))

theorem actual_product_condDistrib
    [StandardBorelSpace (∀ j,A j)] [Nonempty (∀ j,A j)] :
    condDistrib (id : (∀ j,A j)→(∀ j,A j)) (fun x j=>g j (x j)) (Measure.infinitePi μ)
      =ᵐ[priorLabels μ g] productPosterior μ g := by
  rw [←priorLabels_eq_map]
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
  · exact measurable_pi_lambda _ fun j=>(measurable_of_countable (g j)).comp (measurable_pi_apply j)
  · exact measurable_id
  · rw [priorLabels_eq_map]
    exact actual_product_disintegration μ g

end MultiplicativeConvolutions.IndependentCalendarPosterior
