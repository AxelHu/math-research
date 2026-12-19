import ConditionalPowers.AddressFrames
import ConditionalPowers.UniformFromFrames

/-! Both source inputs of the physical estimates, from the projection
dimension and lower semicontinuity on the actual address law. -/
noncomputable section
namespace ConditionalPowers.GridJump
open MeasureTheory Real Set Filter Topology
open TransferStops BernoulliPrepend RealStopGeometry NormalizedWordOperator DimensionSourceCap

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
    {J : Type*} [Fintype J] [DecidableEq J]

theorem source_inputs
    (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i a, δ ≤ d i a)
    (pad : ∀ i, A i)
    (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a) * ‖x‖)
    {R : ℝ} (hr : ∀ x, ‖eval code x‖ ≤ R)
    (dim : ((∀ i, T i) →L[ℝ] (J → ℝ)) → ℝ) (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i, T i) →L[ℝ] (J → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (eval code)).map P) (dim P)) :
    (∀ P G, G ∈ closure (frames L d pad) → dim (P.comp G) = dim P) ∧
      UniformGridInput ((addressLaw p).map (eval code)) dim := by
  let B := ∑ i, ∑ a, |d i a|
  have hb : 0 ≤ B := by unfold B; positivity
  have hx (i : I) (a : A i) : d i a ≤ B := by
    apply le_trans (le_abs_self _)
    calc
      _ ≤ ∑ w, |d i w| := Finset.single_le_sum (f:=fun w => |d i w|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      _ ≤ B := Finset.single_le_sum (f:=fun j => ∑ w, |d j w|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hv := AddressFrames.on_actual_frames p hp L b code hm rec d hL pad hb hx dim hl hex
  exact ⟨hv,uniform_input p L b code hm rec d hδ hd pad hL hr dim hl hex hv⟩

end ConditionalPowers.GridJump
