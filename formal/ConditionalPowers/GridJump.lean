import ConditionalPowers.ProjectionGrid

/-! Compare physical grid entropies at any two real times. The same
prefix law enters the entire comparison, including the conditional
distribution of the tail. -/
noncomputable section
namespace ConditionalPowers.GridJump
open MeasureTheory Real Set
open EntropyObservations EntropyLower MeasureLabelEntropy BlockGridGeometry

variable {X : Type*} [MeasurableSpace X] {W : Type*} [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W] {J : Type*} [Fintype J] [DecidableEq J]

def cap (B t : ℝ) : ℕ := ⌈exp t * B⌉₊

def H (μ : Measure X) (F : X → J → ℝ) (B t : ℝ) : ℝ :=
  entropy μ (fun x => observe (cap B t) (exp t • F x))

def error (J : Type*) [Fintype J] (B : ℝ) :=
  2*((Fintype.card J:ℝ)*log 3) + (Fintype.card J:ℝ)*log (2*(⌈B⌉₊:ℝ)+1)

omit [DecidableEq J] in
theorem coord {y : J → ℝ} {B : ℝ} (hy : ‖y‖ ≤ B) (t : ℝ) (j : J) :
    |(exp t • y) j| ≤ (cap B t:ℝ) := by
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ j).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left hy (exp_pos _).le).trans (Nat.le_ceil _)

/-- At time t, condition on a finite prefix and compare the next l
units of log scale with a fresh projected tail. -/
theorem step (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → W) (hw : Measurable w)
    (T : W → X → X) (ht : ∀ i, Measurable (T i))
    (hT : ∀ i, μ (w ⁻¹' {i}) ≠ 0 →
      (ProbabilityTheory.cond μ (w ⁻¹' {i})).map (T i) = μ)
    (F : X → J → ℝ) (hf : Measurable F)
    (V : W → X → J → ℝ) (hv : ∀ i, Measurable (V i)) (b : W → J → ℝ)
    (B t : ℝ) (hb : ∀ x, ‖F x‖ ≤ B) (hV : ∀ x, ‖V (w x) (T (w x) x)‖ ≤ B)
    (h : ∀ x, F x = b (w x) + (exp t)⁻¹ • V (w x) (T (w x) x))
    {l : ℝ} (hl : 0 ≤ l) :
    H μ F B t + (∑ i, labelProbability μ w i * H μ (V i) B l) - error J B ≤
      H μ F B (t+l) := by
  let z (x : X) := exp (t+l) • F x
  let G (i : W) (x : X) := exp l • V i x
  have he (x : X) : exp (-l) • z x = exp t • F x := by
    unfold z
    rw [smul_smul,← exp_add,show -l+(t+l)=t by ring]
  have hsplit (x : X) : z x = G (w x) (T (w x) x) + exp (t+l) • b (w x) := by
    unfold z G
    rw [h x,smul_add,add_comm,smul_smul,exp_add,mul_comm (exp t),
      mul_assoc,mul_inv_cancel₀ (exp_pos t).ne',mul_one]
  have hcenter (x : X) : ‖exp (-l) • z x - exp t • b (w x)‖ ≤ (⌈B⌉₊:ℝ) := by
    rw [he,h x,smul_add,add_sub_cancel_left,smul_inv_smul₀ (exp_pos t).ne']
    exact (hV x).trans (Nat.le_ceil _)
  have h' := grid_block_gain μ μ w hw T ht hT z (hf.const_smul (exp (t+l)))
    G (fun i => (hv i).const_smul (exp l)) (fun i => exp (t+l) • b i)
    (fun i => exp t • b i) (cap B t) (cap B (t+l)) (cap B l) ⌈B⌉₊
    (exp_pos (-l)).le (exp_le_one_iff.mpr (neg_nonpos.mpr hl))
    (fun x => coord (hb x) (t+l)) hsplit hcenter
  dsimp only at h'
  simp only [he] at h'
  unfold error
  rw [← sub_sub]
  exact h'

end ConditionalPowers.GridJump
