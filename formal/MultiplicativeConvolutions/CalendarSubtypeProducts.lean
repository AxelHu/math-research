import MultiplicativeConvolutions.DependentStoppedCalendarLaw
import MultiplicativeConvolutions.FiniteGridObservationEntropy
import Mathlib.MeasureTheory.Constructions.Pi

/-! Splitting the actual time-dependent infinite product independently across any set of arms, and restricting a complete calendar to those arms. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarSubtypeProducts
open MeasureTheory Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
variable {I : Type*} {A : I→Type*} [∀ i,MeasurableSpace (A i)]
def curry (w : (p : I×ℕ)→A p.1) (i : I) (n : ℕ):=w (i,n)
def uncurry (w : (i : I)→ℕ→A i) (p : I×ℕ):=w p.1 p.2
theorem measurable_curry : Measurable (curry (A:=A)):=measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun n=>measurable_pi_apply (i,n)
theorem measurable_uncurry : Measurable (uncurry (A:=A)):=measurable_pi_lambda _ fun p=>(measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
variable [Fintype I] (M : ∀ i,ℕ→Measure (A i)) [∀ i n,IsProbabilityMeasure (M i n)]
theorem curry_preserving : MeasurePreserving curry (Measure.infinitePi (fun p : I×ℕ=>M p.1 p.2))
    (Measure.pi (fun i=>Measure.infinitePi (M i))):=by
  constructor
  · exact measurable_curry
  rw [←Measure.infinitePi_eq_pi]
  let e:=Equiv.sigmaEquivProd I ℕ
  let H:=MeasurableEquiv.piCongrLeft (fun p : I×ℕ=>A p.1) e
  let P:=MeasurableEquiv.piCurry (fun i (_ : ℕ)=>A i)
  let Q:=Measure.infinitePi (fun p : Σ _:I,ℕ=>M p.1 p.2)
  have eq : Q.map H=Measure.infinitePi (fun p : I×ℕ=>M p.1 p.2):=Measure.infinitePi_map_piCongrLeft (fun p : I×ℕ=>M p.1 p.2) e
  have hcomp : (curry (A:=A)) ∘ H=P:=by funext x i n;rfl
  rw [←eq]
  calc
    _ = Q.map (curry ∘ H):=Measure.map_map (measurable_curry (A:=A)) H.measurable
    _ = Q.map P:=congrArg (fun f=>Q.map f) hcomp
    _ = _:=Measure.infinitePi_map_piCurry (κ:=fun _:I=>ℕ) M
theorem uncurry_preserving : MeasurePreserving (uncurry (A:=A)) (Measure.pi (fun i=>Measure.infinitePi (M i)))
    (Measure.infinitePi (fun p : I×ℕ=>M p.1 p.2)):=by
  constructor
  · exact measurable_uncurry
  rw [←(curry_preserving M).map_eq,Measure.map_map (measurable_uncurry (A:=A)) (measurable_curry (A:=A))]
  exact Measure.map_id
variable (p : I→Prop) [DecidablePred p]
theorem split_preserving :
    MeasurePreserving (fun w : (z : I×ℕ)→A z.1=>((fun i : {i // ¬p i}=>curry w i),(fun i : Subtype p=>curry w i)))
    (Measure.infinitePi (fun z : I×ℕ=>M z.1 z.2))
    ((Measure.pi (fun i : {i // ¬p i}=>Measure.infinitePi (M i))).prod
      (Measure.pi (fun i : Subtype p=>Measure.infinitePi (M i)))):=by
  exact Measure.measurePreserving_swap.comp ((measurePreserving_piEquivPiSubtypeProd (fun i=>Measure.infinitePi (M i)) p).comp (curry_preserving M))
theorem restrict_preserving :
    MeasurePreserving (fun w : (z : I×ℕ)→A z.1=>fun z : Subtype p×ℕ=>w (z.1,z.2))
      (Measure.infinitePi (fun z : I×ℕ=>M z.1 z.2))
      (Measure.infinitePi (fun z : Subtype p×ℕ=>M z.1 z.2)):=by
  exact (uncurry_preserving (fun i : Subtype p=>M i)).comp (measurePreserving_snd.comp (split_preserving M p))

theorem obsEntropy_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z]
    (μ : Measure X) {ν : Measure Y} {f : X→Y} (hf : MeasurePreserving f μ ν) {g : Y→Z} (hg : Measurable g) :
    obsEntropy μ (g ∘ f)=obsEntropy ν g:=by
  rw [←hf.map_eq]
  unfold obsEntropy
  congr 1
  funext z
  unfold obsWeight
  rw [Measure.map_apply hf.measurable (hg (measurableSet_singleton z))]
  rfl
end MultiplicativeConvolutions.CalendarSubtypeProducts
