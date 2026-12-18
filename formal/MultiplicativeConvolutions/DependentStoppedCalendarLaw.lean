import MultiplicativeConvolutions.CalendarStoppedPosteriorSplit
import MultiplicativeConvolutions.CalendarPosteriorSupport
import MultiplicativeConvolutions.BernoulliPrefixLaw

/-! The actual path space permits a different finite alphabet on each
arm. This module transfers the whole calendar posterior to that space
and splits it into the finite stopping word and untouched tail. -/
noncomputable section
namespace MultiplicativeConvolutions.DependentStoppedCalendarLaw

open Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.CalendarInhomogeneousTails
open MultiplicativeConvolutions.CalendarStoppedPosteriorSplit
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical ENNReal

variable {I : Type*} {X L : I→Type*} [∀ i,MeasurableSpace (X i)]

abbrev Flat (X : I→Type*) := ∀ p : I×ℕ,X p.1
abbrev Prefix (n : I→ℕ) (X : I→Type*) := ∀ p : Σ i,Fin (n i),X p.1

def pre (n : I→ℕ) (x : Flat X) : Prefix n X := fun p=>x (p.1,p.2.val)
def rest (n : I→ℕ) (x : Flat X) : Flat X := fun p=>x (p.1,n p.1+p.2)

theorem measurable_pre (n : I→ℕ) : Measurable (pre (X:=X) n) :=
  measurable_pi_lambda _ fun p=>measurable_pi_apply (p.1,p.2.val)

theorem measurable_rest (n : I→ℕ) : Measurable (rest (X:=X) n) :=
  measurable_pi_lambda _ fun p=>measurable_pi_apply (p.1,n p.1+p.2)

theorem dependent_split_all_arms (μ : ∀ p : I×ℕ,Measure (X p.1))
    [∀ j,IsProbabilityMeasure (μ j)] (n : I→ℕ) :
    (Measure.infinitePi μ).map (fun x=>(pre n x,rest n x)) =
      (Measure.infinitePi (fun p : Σ i,Fin (n i)=>μ (p.1,p.2.val))).prod
        (Measure.infinitePi (fun p : I×ℕ=>μ (p.1,n p.1+p.2))) := by
  let e := cutIndexEquiv n
  let E := MeasurableEquiv.piCongrLeft (fun p : I×ℕ=>X p.1) e
  let S := MeasurableEquiv.sumPiEquivProdPi (fun p : (Σ i,Fin (n i))⊕(I×ℕ)=>X (e p).1)
  have hE : (Measure.infinitePi (fun i=>μ (e i))).map E=Measure.infinitePi μ :=
    Measure.infinitePi_map_piCongrLeft μ e
  have hS : ((Measure.infinitePi (fun p : Σ i,Fin (n i)=>μ (p.1,p.2.val))).prod
      (Measure.infinitePi (fun p : I×ℕ=>μ (p.1,n p.1+p.2)))).map S.symm =
        Measure.infinitePi (fun i=>μ (e i)) := product_join (fun i=>μ (e i))
  have hMap : (fun x : Flat X=>(pre n x,rest n x))=S ∘ E.symm := by
    funext x
    rfl
  calc
    _ = ((Measure.infinitePi μ).map E.symm).map S := by
      rw [hMap]
      exact (Measure.map_map S.measurable E.symm.measurable).symm
    _ = (Measure.infinitePi (fun i=>μ (e i))).map S := by rw [←hE,E.map_symm_map]
    _ = _ := by
      rw [←hS]
      exact S.map_map_symm

theorem dependent_stopped_posterior_split [∀ i,MeasurableSpace (L i)]
    [∀ i,MeasurableSingletonClass (X i)] [∀ i,MeasurableSingletonClass (L i)]
    [∀ i,Fintype (X i)] [∀ i,Fintype (L i)]
    (μ : ∀ i,Measure (X i)) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,X i→L i)
    (n : Flat L→I→ℕ) (c : Flat L) :
    (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c).map
      (fun x=>(pre (n c) x,rest (n c) x)) =
      (Measure.infinitePi (fun p : Σ i,Fin (n c i)=>
        atomKernel (μ p.1) (g p.1) (c (p.1,p.2.val)))).prod
        (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) (rest (n c) c)) := by
  exact dependent_split_all_arms (fun p=>atomKernel (μ p.1) (g p.1) (c p)) (n c)

theorem original_path_unflatten [Fintype I] {m : I→ℕ}
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi (fun p : I×ℕ=>μ p.1)).map
      (fun x i j=>x (i,j)) = Measure.pi (fun i=>law (μ i)) := by
  rw [←Measure.infinitePi_eq_pi]
  let e := Equiv.sigmaEquivProd I ℕ
  let H := MeasurableEquiv.piCongrLeft (fun p : I×ℕ=>Fin (m p.1)) e
  let P := MeasurableEquiv.piCurry (fun i (_ : ℕ)=>Fin (m i))
  let Q := Measure.infinitePi (fun p : Σ _ : I,ℕ=>μ p.1)
  have hH : Q.map H=Measure.infinitePi (fun p : I×ℕ=>μ p.1) :=
    Measure.infinitePi_map_piCongrLeft (fun p : I×ℕ=>μ p.1) e
  have hc : (fun (x : Flat fun i=>Fin (m i)) i j=>x (i,j)) ∘ H=P := by
    funext x i j
    rfl
  have hfun : Measurable (fun (x : Flat fun i=>Fin (m i)) i j=>x (i,j)) :=
    measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)
  rw [←hH]
  calc
    _ = Q.map ((fun (x : Flat fun i=>Fin (m i)) i j=>x (i,j)) ∘ H) :=
      Measure.map_map hfun H.measurable
    _ = Q.map P := congrArg (fun f=>Q.map f) hc
    _ = _ := Measure.infinitePi_map_piCurry (κ:=fun _ : I=>ℕ) (fun i _=>μ i)

end MultiplicativeConvolutions.DependentStoppedCalendarLaw
