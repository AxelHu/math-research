import ConditionalPowers.BernoulliPrepend

/-! Regroup the Bernoulli coordinates without identifying the different
alphabets. The address law on pairs is exactly the product of the laws
of infinite words. -/
noncomputable section
namespace MovingLinks
open MeasureTheory ConditionalPowers ConditionalPowers.BernoulliPrepend
open ConditionalPowers.TransferStops

variable {I : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]

theorem regroup (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)] :
    addressLaw p = Measure.infinitePi (fun i => Measure.infinitePi (fun _ : ℕ => p i)) := by
  let X : (Σ _ : I, ℕ) → Type _ := fun q => A q.1
  let e : (I × ℕ) ≃ (Σ _ : I, ℕ) := (Equiv.sigmaEquivProd I ℕ).symm
  let B := MeasurableEquiv.piCongrLeft X e
  let C := MeasurableEquiv.piCurry (fun i : I => fun _ : ℕ => A i)
  have hc : BernoulliPrepend.curry (A:=A) = C ∘ B := by
    funext x i j
    exact (MeasurableEquiv.piCongrLeft_apply_apply e (β:=X) x (i,j)).symm
  have hb : (Measure.infinitePi (fun q : I × ℕ => p q.1)).map B =
      Measure.infinitePi (fun q : (Σ _ : I, ℕ) => p q.1) :=
    Measure.infinitePi_map_piCongrLeft (X:=X) (fun q => p q.1) e
  rw [addressLaw,hc]
  refine (Measure.map_map (μ:=Measure.infinitePi (fun q : I × ℕ => p q.1)) C.measurable B.measurable).symm.trans ?_
  refine (congrArg (fun μ => Measure.map C μ) hb).trans ?_
  exact Measure.infinitePi_map_piCurry (X:=fun i : I => fun _ : ℕ => A i)
    (fun i _ => p i)

variable [Fintype I] {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]

theorem product_law (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (code : ∀ i, (ℕ → A i) → Y i) (hc : ∀ i, Measurable (code i)) :
    (addressLaw p).map (fun z : Addr A => fun i => code i (z i)) =
      Measure.pi (fun i => (Measure.infinitePi (fun _ : ℕ => p i)).map (code i)) := by
  letI (i : I) : IsProbabilityMeasure ((Measure.infinitePi (fun _ : ℕ => p i)).map (code i)) :=
    Measure.isProbabilityMeasure_map (hc i).aemeasurable
  rw [regroup, Measure.infinitePi_map_pi _ hc, Measure.infinitePi_eq_pi]

#print axioms product_law
end MovingLinks
