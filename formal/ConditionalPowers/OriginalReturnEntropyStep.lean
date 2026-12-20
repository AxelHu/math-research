import ConditionalPowers.EntropyObservations
import ConditionalPowers.IndependentSuffix

/-! Information gained at a single Bernoulli letter. The conditional
tail law is the actual product law, including when different letters
represent the same similarity. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Real
namespace ConditionalPowers.OriginalReturnInformation
open EntropyObservations EntropyFromLabels MeasureLabelEntropy

variable {A : Type} [MeasurableSpace A]

abbrev stream (p : Measure A) [IsProbabilityMeasure p] :=
  Measure.infinitePi (fun _ : ℕ => p)

def cons (a : A) (z : ℕ → A) : ℕ → A := fun n => Nat.casesOn n a z

def head (z : ℕ → A) := z 0
def suffix (z : ℕ → A) (n : ℕ) := z (1+n)

theorem measurable_cons (a : A) : Measurable (cons a) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

theorem measurable_head : Measurable (head (A := A)) := measurable_pi_apply _

theorem measurable_suffix : Measurable (suffix (A := A)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

omit [MeasurableSpace A] in
theorem cons_head (z : ℕ → A) : cons (head z) (suffix z) = z := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change z (1+n) = z (n+1)
    rw [Nat.add_comm]

variable [MeasurableSingletonClass A] {I : Type} [Fintype I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

theorem fresh (p : Measure A) [IsProbabilityMeasure p] (a : A)
    (ha : stream p (head ⁻¹' {a}) ≠ 0) :
    (cond (stream p) (head ⁻¹' {a})).map suffix = stream p := by
  have he : head ⁻¹' {a} = {z : ℕ → A | ∀ i : Fin 1, z i = a} := by
    ext z
    simp [head]
  rw [he] at ha ⊢
  exact IndependentSuffix.iid_drop_conditioned p 1 (fun _ => a) ha

theorem given (p : Measure A) [IsProbabilityMeasure p] (a : A)
    (ha : stream p (head ⁻¹' {a}) ≠ 0)
    (f : (ℕ → A) → I) (hf : Measurable f) :
    entropy (cond (stream p) (head ⁻¹' {a})) f =
      entropy (stream p) (f ∘ cons a) := by
  let μ := cond (stream p) (head ⁻¹' {a})
  have he : (f ∘ cons a) ∘ suffix =ᵐ[μ] f := by
    apply ae_cond_of_forall_mem (measurable_head (measurableSet_singleton a))
    intro z hz
    change head z = a at hz
    change f (cons a (suffix z)) = f z
    rw [←hz,cons_head]
  calc
    _ = entropy (μ.map f) id := by
      rw [entropy_map_observation _ _ _ hf measurable_id,Function.id_comp]
    _ = entropy (μ.map ((f ∘ cons a) ∘ suffix)) id := by rw [Measure.map_congr he]
    _ = entropy (μ.map suffix) (f ∘ cons a) := by
      rw [←Measure.map_map (hf.comp (measurable_cons a)) measurable_suffix,
        entropy_map_observation _ _ _ (hf.comp (measurable_cons a)) measurable_id,
        Function.id_comp]
    _ = _ := by rw [show μ.map suffix = stream p from fresh p a ha]

variable [Fintype A]

theorem continuation (p : Measure A) [IsProbabilityMeasure p]
    (f : (ℕ → A) → I) (hf : Measurable f)
    {u : ℝ} (h : ∀ a, u ≤ entropy (stream p) (f ∘ cons a)) :
    u ≤ conditionalEntropy (stream p) head f := by
  rw [conditional_entropy_rows _ _ _ measurable_head hf]
  calc
    u = ∑ a, labelProbability (stream p) head a * u := by
      rw [←Finset.sum_mul,label_total _ _ measurable_head,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : stream p (head ⁻¹' {a}) = 0
      · simp [labelProbability,Measure.real,ha]
      · rw [given p a ha f hf]
        exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

theorem gain (p : Measure A) [IsProbabilityMeasure p]
    (f : (ℕ → A) → I) (hf : Measurable f) (g : A → J)
    (W : I → Finset J) {B : ℝ} (hB : 0 < B) (size : ∀ i, ((W i).card : ℝ) ≤ B)
    (recover : ∀ z, g (head z) ∈ W (f z))
    {u : ℝ} (h : ∀ a, u ≤ entropy (stream p) (f ∘ cons a)) :
    entropy p g + u - log B ≤ entropy (stream p) f := by
  classical
  have mg : Measurable g := measurable_of_finite _
  have hg := mg.comp (measurable_head (A := A))
  have h₁ := observation_chain (stream p) head (g ∘ head) f measurable_head hg hf
  have h₂ := continuation p f hf h
  have h₃ := bounded_conditional_entropy (stream p) f (g ∘ head) hf hg
    W hB size (Eventually.of_forall recover)
  have h₄ := bounded_conditional_entropy (stream p) head (g ∘ head) measurable_head hg
    (fun a => {g a}) zero_lt_one (fun _ => by simp)
    (Eventually.of_forall fun _ => Finset.mem_singleton_self _)
  have he : entropy (stream p) (g ∘ head) = entropy p g := by
    rw [←entropy_map_observation _ _ _ measurable_head mg]
    exact congrArg (fun μ => entropy μ g) (Measure.infinitePi_map_eval (fun _ : ℕ => p) 0)
  rw [he] at h₁
  rw [log_one] at h₄
  linarith

end ConditionalPowers.OriginalReturnInformation
