import ConditionalPowers.GridMixture
import ConditionalPowers.VariableBlockRate

/-! The selected length advances the entropy of the same original
projection at every time, using only a single actual stop. In
particular the normalization errors do not compound. -/
noncomputable section
namespace ConditionalPowers.GridJump
open MeasureTheory Real Set Filter Topology
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator EntropyObservations MeasureLabelEntropy
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
    {J : Type*} [Fintype J] [DecidableEq J]

theorem accumulate
    (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i a, δ ≤ d i a)
    (pad : ∀ i, A i)
    {K : Set ((∀ i, T i) →L[ℝ] (J → ℝ))} {P : (∀ i, T i) →L[ℝ] (J → ℝ)}
    (hp : P ∈ K) (hcomp : ∀ G ∈ closure (frames L d pad), P.comp G ∈ K)
    {B s : ℝ} (hb : ∀ Q ∈ K, ∀ x, ‖Q (eval code x)‖ ≤ B) (hs : 0 ≤ s)
    {M : ℕ} (hsel : ∀ (N : I → ℕ) (q : Words A N → ℝ), (∀ i, 0 ≤ q i) →
      (∑ i, q i = 1) → ∀ f : Words A N → K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
        s*m + error J B ≤ ∑ i, q i * ProjectionGrid.info (addressLaw p) _ (eval code) B m (f i).val)
    (l : ℝ) (hl : 0 ≤ l) :
    s*l - (s*M + error J B) ≤ H (addressLaw p) (P ∘ eval code) B l := by
  let μ := addressLaw p
  let E := eval code
  let F := P ∘ E
  have he : Measurable E := measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  have inc (t : ℝ) (ht : 0 ≤ t) :
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ H μ F B t + s*m ≤ H μ F B (t+m)) ∧
        ∀ u : ℝ, t ≤ u → H μ F B t - error J B ≤ H μ F B u := by
    obtain ⟨N,hN⟩ := horizon d hδ hd t
    let W := read d (fun _ => log (exp t)) N hN pad
    have hw : Measurable W := measurable_read _ _ _ _ _
    let V (w : Words A N) := P.comp (op L (exp t) N pad w)
    have hv (x : Addr A) : V (W x) ∈ K :=
      hcomp _ (subset_closure ⟨exp t,one_le_exp ht,N,hN,x,rfl⟩)
    let U (w : Words A N) := ActualPastLaw.tail (A:=A) (fun i => (w i).1.val)
    have hx (x : Addr A) : P (E x) =
        P (shift L b N pad (W x)) + (exp t)⁻¹ • V (W x) (E (U (W x) x)) := by
      have hy : E x = shift L b N pad (W x) +
          (exp t)⁻¹ • op L (exp t) N pad (W x) (E (U (W x) x)) :=
        RealStopGeometry.split L b code rec d _ N hN pad x (exp t) (exp_pos _).ne'
      rw [hy,map_add,map_smul]
      rfl
    exact mixture μ E he W hw U (fun _ => ActualPastLaw.measurable_tail _)
      (tails p d _ N hN pad) hp V hv (fun w => P (shift L b N pad w))
      hb hx (hsel N _ (fun _ => measureReal_nonneg) (label_total μ W hw))
  exact LawWindows.linear_gain (H μ F B) hs (ProjectionGrid.nonneg μ _) M
    (fun t ht => (inc t ht).1) (fun t u ht hu => (inc t ht).2 u hu) l hl

end ConditionalPowers.GridJump
