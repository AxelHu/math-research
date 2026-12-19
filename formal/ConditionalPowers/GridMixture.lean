import ConditionalPowers.GridJump
import ConditionalPowers.GridTailLaw
import ConditionalPowers.LocalGridGain

/-! An almost-superadditive comparison on the actual law, with the
next common block length selected from the distribution of frames. -/
noncomputable section
namespace ConditionalPowers.GridJump
open MeasureTheory Real Set Filter Topology
open EntropyObservations MeasureLabelEntropy ProjectionGrid

variable {X W Z J : Type*} [MeasurableSpace X] [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype J] [DecidableEq J]

theorem mixture (μ : Measure X) [IsProbabilityMeasure μ] (E : X → Z) (he : Measurable E)
    (w : X → W) (hw : Measurable w)
    (T : W → X → X) (ht : ∀ i, Measurable (T i))
    (hT : ∀ i, μ (w ⁻¹' {i}) ≠ 0 →
      (ProbabilityTheory.cond μ (w ⁻¹' {i})).map (T i) = μ)
    {K : Set (Z →L[ℝ] (J → ℝ))} {P : Z →L[ℝ] (J → ℝ)} (hp : P ∈ K)
    (Q : W → Z →L[ℝ] (J → ℝ)) (hq : ∀ x, Q (w x) ∈ K)
    (b : W → J → ℝ) {B t s : ℝ} (hb : ∀ L ∈ K, ∀ x, ‖L (E x)‖ ≤ B)
    (h : ∀ x, P (E x) = b (w x) + (exp t)⁻¹ • Q (w x) (E (T (w x) x)))
    {N : ℕ} (hsel : ∀ f : W → K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧
      s*m + error J B ≤ ∑ i, labelProbability μ w i * info μ Z E B m (f i).val) :
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ H μ (P ∘ E) B t + s*m ≤ H μ (P ∘ E) B (t+m)) ∧
      ∀ l : ℝ, t ≤ l → H μ (P ∘ E) B t - error J B ≤ H μ (P ∘ E) B l := by
  classical
  let f (i : W) : K := if hi : Q i ∈ K then ⟨Q i,hi⟩ else ⟨P,hp⟩
  have hs : ∀ l : ℝ, 0 ≤ l →
      H μ (P ∘ E) B t +
        (∑ i, labelProbability μ w i * H μ ((f i).val ∘ E) B l) - error J B ≤
      H μ (P ∘ E) B (t+l) := by
    intro l hl
    have hv (x : X) : (f (w x)).val = Q (w x) := by simp [f,hq x]
    exact step μ w hw T ht hT (P ∘ E) (P.continuous.measurable.comp he)
      (fun i => (f i).val ∘ E) (fun i => (f i).val.continuous.measurable.comp he)
      b B t (hb P hp) (fun x => hb _ (f (w x)).property _) (fun x => by
        simp only [Function.comp_apply,hv]
        exact h x) hl
  constructor
  · obtain ⟨m,hm,hm',hg⟩ := hsel f
    refine ⟨m,hm,hm',le_trans ?_ (hs m (by positivity))⟩
    rw [le_sub_iff_add_le,add_assoc]
    exact add_le_add_right hg _
  · intro l hl
    have hh := hs (l-t) (sub_nonneg.mpr hl)
    rw [add_sub_cancel] at hh
    have hnn : 0 ≤ ∑ i, labelProbability μ w i * H μ ((f i).val ∘ E) B (l-t) := by
      apply Finset.sum_nonneg
      intro i _
      unfold H
      exact mul_nonneg measureReal_nonneg (ProjectionGrid.nonneg μ _)
    exact (sub_le_sub (le_add_of_nonneg_right hnn) le_rfl).trans hh

end ConditionalPowers.GridJump
