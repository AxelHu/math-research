import MultiplicativeConvolutions.FiniteCalendarFiberKernel
import MultiplicativeConvolutions.FiniteMixtureEntropyUpper
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact finite-prefix disintegration table, with potentially different
finite alphabets at each coordinate and arbitrary zero-mass labels. The
row masses are the actual independently revealed finite-word masses. -/
noncomputable section
namespace MultiplicativeConvolutions.FinitePosteriorTable
open MeasureTheory Set Finset
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open scoped Classical ENNReal
variable {J : Type*} [Fintype J] {A L : J→Type*}
    [∀ i,Fintype (A i)] [∀ i,Fintype (L i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSpace (L i)]
    [∀ i,MeasurableSingletonClass (A i)] [∀ i,MeasurableSingletonClass (L i)]
    (μ : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,A i→L i)

def prior (y : ∀ i,L i) := ∏ i,((μ i).map (g i)).real {y i}
def row (y : ∀ i,L i) (x : ∀ i,A i) := ∏ i,(atomKernel (μ i) (g i) (y i)).real {x i}
def word (x : ∀ i,A i) := ∏ i,(μ i).real {x i}

theorem sum_atoms {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] : ∑ x,ν.real {x}=1 := by
  simp only [measureReal_def,←ENNReal.toReal_sum (fun _ _=>measure_ne_top ν _),sum_measure_singleton,
    Finset.coe_univ,measure_univ,ENNReal.toReal_one]

theorem sum_product_atoms (ρ : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (ρ i)] :
    ∑ x : (∀ i,A i),∏ i,(ρ i).real {x i}=1 := by
  simpa only [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod] using sum_atoms (Measure.pi ρ)

theorem prior_sum : ∑ y,prior μ g y=1 := by
  letI (i : J) : IsProbabilityMeasure ((μ i).map (g i)) := Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  exact sum_product_atoms (fun i=>(μ i).map (g i))

theorem row_sum (y) : ∑ x,row μ g y x=1 := by
  exact sum_product_atoms (fun i=>atomKernel (μ i) (g i) (y i))

theorem joint_atom (y : ∀ i,L i) (x : ∀ i,A i) :
    prior μ g y*row μ g y x=if (fun i=>g i (x i))=y then word μ x else 0 := by
  have hh i : ((μ i).map (g i)).real {y i}*(atomKernel (μ i) (g i) (y i)).real {x i}=
      if g i (x i)=y i then (μ i).real {x i} else 0 := by
    rw [measureReal_def,measureReal_def,←ENNReal.toReal_mul,atom_joint_mass]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    by_cases e : g i (x i)=y i
    · rw [if_pos e]
      rw [show (fun a=>(g i a,a)) ⁻¹' {(y i,x i)}={x i} by
        ext a;change ((g i a,a)=(y i,x i)) ↔ a=x i
        exact ⟨fun h=>(Prod.mk.inj h).2,fun ha=>by subst a;exact Prod.ext e rfl⟩]
      rfl
    · rw [if_neg e,show (fun a=>(g i a,a)) ⁻¹' {(y i,x i)}=∅ by
        apply Set.eq_empty_iff_forall_notMem.mpr;intro a ha;obtain ⟨hh,rfl⟩ := Prod.mk.inj ha;exact e hh,measure_empty,ENNReal.toReal_zero]
  unfold prior row
  rw [←Finset.prod_mul_distrib]
  simp_rw [hh]
  by_cases h : (fun i=>g i (x i))=y
  · rw [if_pos h];simp only [congrFun h,if_true,word]
  · rw [if_neg h];obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem word_mixture (x : ∀ i,A i) : word μ x=∑ y,prior μ g y*row μ g y x := by
  simp only [joint_atom,Finset.sum_ite_eq,Finset.mem_univ,if_true]

end MultiplicativeConvolutions.FinitePosteriorTable
