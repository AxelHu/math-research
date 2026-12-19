import ConditionalPowers.PinSlabRecurrence
import ConditionalPowers.InvertibleFrames
import ConditionalPowers.ClockPositiveSupport

/-! Scalar slab bounds on the full unrestricted independent pin law. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory Set Real
open TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator StoppedDoubleDeletion
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]

set_option maxHeartbeats 950000 in
/-- No uniform scalar spread or dimension input. A single sufficiently
deep stopping decomposition is reused at every step of the proof. -/
theorem unrestricted (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {m B : ℝ} (hmin : 0 < m) (hd : ∀ i a, m ≤ d i a)
    (hB : 0 ≤ B) (hmax : ∀ i a, d i a ≤ B)
    (pad : ∀ i, A i) (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a) * ‖x‖)
    {R : ℝ} (hr : ∀ x, ‖eval code x‖ ≤ R)
    (full : ∀ P : (∀ i, T i) →L[ℝ] ℝ, ‖P‖ = 1 →
      ∃ x y, P (eval code x) ≠ P (eval code y)) :
    let ν := (addressLaw p).map (eval code)
    ∃ S α : ℝ, 0 < S ∧ 0 < α ∧ ∀ P : (∀ i,T i) →L[ℝ] ℝ, ‖P‖ = 1 →
      ∀ c r : ℝ, 0 < r → ν {x | |P x - c| ≤ r} ≤ ENNReal.ofReal (S*r^α) := by
  classical
  intro ν
  have hcode : Measurable (eval code) :=
    measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hcode.aemeasurable
  have hr' : ∀ᵐ x ∂ν, ‖x‖ ≤ R :=
    (ae_map_iff hcode.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
      (ae_of_all _ hr)
  obtain ⟨δ,hδ,hsep⟩ := separation (eval code) full
  let M := max 1 (R/δ)
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := one_pos.trans_le hM
  have hsmall : M⁻¹ * R ≤ δ := by
    rw [inv_mul_eq_div, div_le_iff₀ hM', mul_comm]
    exact (div_le_iff₀ hδ).mp (le_max_right _ _)
  let N : I → ℕ := fun _ => ⌈log M/m⌉₊
  have hN : ∀ i x, log M ≤ OrdinaryStop.elapsed (d i) x (N i) :=
    PhysicalSimilarityCriterion.horizon hmin d hd _
  let W := read d (fun _ => log M) N hN pad
  let pw := fun w => (addressLaw p).real (W ⁻¹' {w})
  let B₀ := fun w => M⁻¹ • op L M N pad w
  have hs (w) (hw : 0 < pw w) : Function.Surjective (B₀ w) := by
    have he : (W ⁻¹' {w}).Nonempty := by
      by_contra h
      change 0 < (addressLaw p).real (W ⁻¹' {w}) at hw
      rw [not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hw
      exact lt_irrefl _ hw
    obtain ⟨z,hz⟩ := he
    have hF : op L M N pad w ∈ frames L d pad :=
      ⟨M,hM,N,hN,z,congrArg (op L M N pad) (show W z = w from hz).symm⟩
    intro x
    obtain ⟨y,hy⟩ := (InvertibleFrames.bijective L d pad hL hB hmax _ (subset_closure hF)).2 (M • x)
    refine ⟨y,?_⟩
    change M⁻¹ • op L M N pad w y = x
    rw [hy,inv_smul_smul₀ hM'.ne']
  obtain ⟨hpn,hps,hmixture⟩ := mixture_law p L b code hm rec d M hM' N hN pad id measurable_id
  rw [Measure.map_id] at hmixture
  apply recurrence ν pw hpn hps (shift L b N pad) B₀ hs hmixture hδ
  intro P hP c
  obtain ⟨z,hz⟩ := hsep P hP c
  refine ⟨W z,?_,?_⟩
  · have hpos : 0 < addressLaw p (W ⁻¹' {W z}) := by
      have he := (measurable_read d (fun _ => log M) N hN pad) (measurableSet_singleton (W z))
      rw [addressLaw,Measure.map_apply BernoulliPrepend.measurable_curry he]
      exact ClockPositiveSupport.readClock_fiber_pos p hp d _ N hN pad (fun q => z q.1 q.2)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  · filter_upwards [hr'] with x hx
    apply leaves hP hz ((distance L b code rec d hL M hM' N hN pad R hr z).trans hsmall)
    change ‖M⁻¹ • frame L M N pad (W z) x‖ ≤ δ
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hM'.le)]
    exact (mul_le_mul_of_nonneg_left
      ((StoppedFrameBounds.contracting L d hL M hM' N hN pad z x).trans hx)
      (inv_nonneg.mpr hM'.le)).trans hsmall

#print axioms unrestricted
end ConditionalPowers.PinSlab
