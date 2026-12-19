import MultiplicativeConvolutions.ProductObservation
import Mathlib.MeasureTheory.Measure.Support

/-! For a finite independent family, restricting to an arbitrary subtype gives exactly the corresponding product law. A singleton-supported probability on the real line is an actual Dirac mass, so its coordinate in the whole family is almost surely constant. -/
noncomputable section
namespace MultiplicativeConvolutions.ProductLawSplitting
open MeasureTheory Set Filter
open MultiplicativeConvolutions.ProductObservation
theorem point_or_nontrivial (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ¬ν.support.Nontrivial) :
    ∃ c : ℝ,ν=Measure.dirac c ∧ ∀ᵐ x ∂ν,x=c := by
  obtain ⟨c,hc⟩:=Measure.nonempty_support (μ:=ν) (NeZero.ne _)
  have hS:=Set.not_nontrivial_iff.mp h
  have he : ∀ᵐ x ∂ν,x=c:=(show ∀ᵐ x ∂ν,x∈ν.support from Measure.support_mem_ae).mono (fun x hx=>hS hx hc)
  refine ⟨c,?_,he⟩
  calc
    ν = ν.map id := Measure.map_id.symm
    _ = ν.map (fun _=>c) := Measure.map_congr he
    _ = Measure.dirac c := by simp
variable {I : Type*} [Fintype I] (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
theorem restrict_preserving (p : I→Prop) [DecidablePred p] :
    MeasurePreserving (fun x : I→ℝ=>fun i : Subtype p=>x i) (Measure.pi ν) (Measure.pi (fun i : Subtype p=>ν i)) := by
  let a:=Measure.pi (fun i : Subtype p=>ν i)
  let b:=Measure.pi (fun i : {i // ¬p i}=>ν i)
  exact (measurePreserving_fst (μ:=a) (ν:=b)).comp (measurePreserving_piEquivPiSubtypeProd ν p)
theorem extend_product_ac (p : I→Prop) [DecidablePred p]
    (hc : ∀ i : {i // ¬p i},∃ c : ℝ,c≠0 ∧ ∀ᵐ x ∂ν i,x=c)
    (h : (Measure.pi (fun i : Subtype p=>ν i)).map observation≪volume) :
    (Measure.pi ν).map observation≪volume := by
  classical
  choose c hnon hconst using hc
  have hfull (i : {i // ¬p i}) : ∀ᵐ x ∂Measure.pi ν,x i=c i:=(measurePreserving_eval ν i.val).quasiMeasurePreserving.ae (hconst i)
  let T (x : I→ℝ):=∏ i : Subtype p,x i
  let Z (x : I→ℝ):=∏ i : {i // ¬p i},x i
  have ht : Measurable T:=continuous_observation.measurable.comp (restrict_preserving ν p).measurable
  have hT : (Measure.pi ν).map T≪volume:=by
    rw [show T=observation ∘ (fun x : I→ℝ=>fun i : Subtype p=>x i) from rfl,←Measure.map_map continuous_observation.measurable (restrict_preserving ν p).measurable,(restrict_preserving ν p).map_eq]
    exact h
  have hz : Z=ᵐ[Measure.pi ν]fun _=>∏ i,c i:=by
    filter_upwards [ae_all_iff.mpr hfull] with x hx
    exact Finset.prod_congr rfl (fun i _=>hx i)
  have eq : observation=(fun x : I→ℝ=>Z x*T x):=by
    funext x
    rw [mul_comm]
    exact (Fintype.prod_subtype_mul_prod_subtype p x).symm
  rw [eq]
  exact drop_constant_factor _ ht (Finset.prod_ne_zero_iff.mpr (fun i _=>hnon i)) hz hT
end MultiplicativeConvolutions.ProductLawSplitting
