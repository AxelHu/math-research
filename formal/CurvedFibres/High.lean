import CurvedFibres.Groups

/-!
# The angular law and the change of outer weights

This part uses the self-similar identity on a finite cut, without any
assumption of separation. The tested angular law includes a parameter
sampled independently from the source.
-/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

namespace CurvedFibres

variable {I J X A Ω Θ R : Type*}

/-- Exact angular law after combining the prefix with a genuine tail. -/
theorem angleLaw_eq [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Θ]
    (W : Finset I) (p : I → ℝ≥0∞) (μ : Measure X) (σ : Measure A) [SFinite σ]
    (f : I → X → X) (hf : ∀ i ∈ W, Measurable (f i))
    (hμ : μ = ∑ i ∈ W, p i • μ.map (f i))
    {θ : X × A → Θ} (hθ : Measurable θ) :
    angleLaw W p (μ.prod σ) (fun i u => θ (f i u.1, u.2)) = (μ.prod σ).map θ := by
  ext E hE
  let g := fun x => σ (Prod.mk x ⁻¹' (θ ⁻¹' E))
  have hg : Measurable g := measurable_measure_prodMk_left (hθ hE)
  rw [angleLaw, Measure.finset_sum_apply, Measure.map_apply hθ hE, Measure.prod_apply (hθ hE)]
  have he : (∫⁻ x, g x ∂μ) = ∑ i ∈ W, p i * ∫⁻ x, g (f i x) ∂μ := by
    calc
      _ = ∫⁻ x, g x ∂(∑ i ∈ W, p i • μ.map (f i)) := by rw [← hμ]
      _ = _ := by
        rw [lintegral_finset_sum_measure]
        refine sum_congr rfl fun i hi => ?_
        rw [lintegral_smul_measure, lintegral_map hg (hf i hi)]
        rfl
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun i hi => ?_
  have hsm : Measurable fun u : X × A => θ (f i u.1, u.2) :=
    hθ.comp (((hf i hi).comp measurable_fst).prodMk measurable_snd)
  rw [Measure.smul_apply, Measure.map_apply hsm hE, Measure.prod_apply (hsm hE)]
  rfl

/-- Concatenating an outer cut with an independent inner cut gives another
exact mixture, including when many different pairs code the same map. -/
theorem paired_cut [MeasurableSpace X]
    (W : Finset I) (V : Finset J) (p : I → ℝ≥0∞) (b : J → ℝ≥0∞)
    (μ : Measure X) (f : I → X → X) (g : J → X → X)
    (hf : ∀ i ∈ W, Measurable (f i)) (hg : ∀ j ∈ V, Measurable (g j))
    (hw : μ = ∑ i ∈ W, p i • μ.map (f i))
    (hv : μ = ∑ j ∈ V, b j • μ.map (g j)) :
    μ = ∑ u ∈ W ×ˢ V, (p u.1 * b u.2) • μ.map (f u.1 ∘ g u.2) := by
  ext E hE
  refine Eq.trans (congrArg (fun R : Measure X => R E) hw) ?_
  simp only [Measure.finset_sum_apply, Finset.sum_product, Measure.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Measure.map_apply (hf i hi) hE]
  have hpart := congrArg (fun R : Measure X => R (f i ⁻¹' E)) hv
  simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul] at hpart
  rw [hpart, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Measure.map_apply (hg j hj) ((hf i hi) hE),
    Measure.map_apply ((hf i hi).comp (hg j hj)) hE, mul_assoc]
  rfl

/-- Product probabilities of actual words. -/
def wordMass (p : I → ℝ≥0∞) (w : List I) : ℝ≥0∞ := (w.map p).prod

theorem wordMass_le {p b : I → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ i, p i ≤ c * b i)
    (w : List I) : wordMass p w ≤ c ^ w.length * wordMass b w := by
  induction w with
  | nil => simp [wordMass]
  | cons i w ih =>
    simp only [wordMass, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc
      _ ≤ (c * b i) * (c ^ w.length * wordMass b w) := mul_le_mul' (h i) ih
      _ = _ := by unfold wordMass; ac_rfl

/-- The high-frequency bound counts the rotations of the whole pair of words.
The factor for changing the weights depends only on the outer length. -/
theorem high_switch [DecidableEq R] [MeasurableSpace Ω] [MeasurableSpace Θ]
    (W : Finset (List I)) (V : Finset J) (p b : I → ℝ≥0∞) (bv : J → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : 1 ≤ c) (hpb : ∀ i, p i ≤ c * b i)
    {N : ℕ} (hN : ∀ w ∈ W, w.length ≤ N)
    (m : Measure Ω) (θ : List I × J → Ω → Θ) (hθ : ∀ i ∈ W ×ˢ V, Measurable (θ i))
    (rot : List I × J → R) (U : R → Θ → ℝ≥0∞) (hU : ∀ r, Measurable (U r))
    (F : List I × J → Ω → ℝ≥0∞)
    (hF : ∀ i ∈ W ×ˢ V, ∀ a, F i a ≤ U (rot i) (θ i a))
    {B : ℝ≥0∞} (hband : ∀ r, ∫⁻ t, U r t ∂angleLaw (W ×ˢ V)
      (fun i => wordMass b i.1 * bv i.2) m θ ≤ B) :
    mix (W ×ˢ V) (fun i => wordMass p i.1 * bv i.2) (fun i => ∫⁻ a, F i a ∂m)
      ≤ c ^ N * (((W ×ˢ V).image rot).card * B) := by
  let wt : List I × J → ℝ≥0∞ := fun i => wordMass b i.1 * bv i.2
  have hmix : mix (W ×ˢ V) wt (fun i => ∫⁻ a, F i a ∂m)
      ≤ ((W ×ˢ V).image rot).card * B := by
    refine mix_tags _ _ rot _ (fun r i => ∫⁻ a, U r (θ i a) ∂m) ?_ ?_
    · exact fun i hi => lintegral_mono (hF i hi)
    · intro r _
      rw [mix_angle _ _ _ _ hθ (hU r)]
      exact hband r
  apply le_trans _ (mul_le_mul_right hmix (c ^ N))
  unfold mix
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hw := (wordMass_le hpb i.1).trans
    (mul_le_mul_left (pow_le_pow_right₀ hc (hN i.1 (Finset.mem_product.mp hi).1)) _)
  dsimp only [wt]
  rw [← mul_assoc (c ^ N), ← mul_assoc (c ^ N)]
  exact mul_le_mul_left (mul_le_mul_left hw _) _

end CurvedFibres
