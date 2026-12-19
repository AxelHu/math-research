import MultiplicativeConvolutions.InfiniteSparseFourier
import Mathlib.MeasureTheory.Measure.Prod

/-! A measurable family of probability-preserving changes of fibre
coordinates preserves the joint independent product measure. -/
noncomputable section
namespace MultiplicativeConvolutions.ProductFibreReparameterization
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FairCoinFourier

theorem map_product_preserve_fibres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : X×Y→Y) (hT : Measurable T) (hFib : ∀ x,ν.map (fun y=>T (x,y))=ν) :
    (μ.prod ν).map (fun p=>(p.1,T p))=μ.prod ν := by
  have hF : Measurable (fun p : X×Y=>(p.1,T p)) := measurable_fst.prodMk hT
  ext E hE
  rw [Measure.map_apply hF hE,Measure.prod_apply (hF hE),Measure.prod_apply hE]
  apply lintegral_congr
  intro x
  have hTx : Measurable (fun y=>T (x,y)) := hT.comp measurable_prodMk_left
  have H : ν.map (fun y=>T (x,y)) (Prod.mk x ⁻¹' E)=ν (Prod.mk x ⁻¹' E) :=
    congrArg (fun m : Measure Y=>m (Prod.mk x ⁻¹' E)) (hFib x)
  rw [Measure.map_apply hTx (measurable_prodMk_left hE)] at H
  exact H

theorem map_law_preserving_coordinates {m : ℕ} (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (T : ℕ→Fin m→Fin m) (hT : ∀ j,μ.map (T j)=μ) :
    (law μ).map (fun x j=>T j (x j))=law μ := by
  simp only [law,infinitePi_map_pi (fun _ : ℕ=>μ) (fun j=>(measurable_of_countable (T j))),hT]

def orientBits (B : Set ℕ) (x : ℕ→Fin 2) (j : ℕ) : Fin 2 := by
  classical
  exact if j∈B then Equiv.swap (0:Fin 2) 1 (x j) else x j

theorem fair_map_swap : fair.map (Equiv.swap (0:Fin 2) 1)=fair := by
  classical
  apply Measure.ext_iff_singleton.mpr
  intro j
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have E : (Equiv.swap (0:Fin 2) 1) ⁻¹' {j}={Equiv.swap (0:Fin 2) 1 j} := by
    ext x
    change Equiv.swap (0:Fin 2) 1 x=j ↔ x=Equiv.swap (0:Fin 2) 1 j
    simpa only [Equiv.symm_swap] using
      ((Equiv.swap (0:Fin 2) 1).apply_eq_iff_eq_symm_apply (x:=x) (y:=j))
  rw [E]
  have H (j : Fin 2) : fair {j}=ENNReal.ofReal (1/2) := by
    rw [←ofReal_measureReal (measure_ne_top _ _),fair_atom]
  rw [H,H]

theorem orientBits_preserves (B : Set ℕ) :
    (law fair).map (orientBits B)=law fair := by
  classical
  apply map_law_preserving_coordinates fair (fun j k=>if j∈B then Equiv.swap (0:Fin 2) 1 k else k)
  intro j
  by_cases hj : j∈B <;> simp [hj,fair_map_swap]

end MultiplicativeConvolutions.ProductFibreReparameterization
