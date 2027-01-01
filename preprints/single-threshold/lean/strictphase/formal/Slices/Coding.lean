import Heights.Application

/-! # A controlled section at the first differing letter -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Linear

open Address
variable {L E : Type*} [Fintype L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : L → E →ₗ[ℝ] E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖A i x‖ ≤ ρ * ‖x‖)

def point (A : L → E →ₗ[ℝ] E) (ω : ℕ → L) (b : L → E) := coded (Address.affine A b) ω

omit [Fintype L] in
lemma partial_add (A : L → E →ₗ[ℝ] E) (b c : L → E) (n : ℕ) (ω : ℕ → L) :
    partialPoint (Address.affine A (b+c)) n ω =
      partialPoint (Address.affine A b) n ω + partialPoint (Address.affine A c) n ω := by
  induction n generalizing ω with
  | zero => simp [partialPoint]
  | succ n ih =>
    simp only [partialPoint,Address.affine,Pi.add_apply,ih,map_add]
    abel

omit [Fintype L] in
lemma partial_smul (A : L → E →ₗ[ℝ] E) (r : ℝ) (b : L → E) (n : ℕ) (ω : ℕ → L) :
    partialPoint (Address.affine A (r • b)) n ω =
      r • partialPoint (Address.affine A b) n ω := by
  induction n generalizing ω with
  | zero => simp [partialPoint]
  | succ n ih => simp only [partialPoint,Address.affine,Pi.smul_apply,ih,map_smul,smul_add]

variable [CompleteSpace E]

def code (hρ : 0 ≤ ρ) (hl : ρ < 1) (hA : ∀ i x, ‖A i x‖ ≤ ρ * ‖x‖)
    (ω : ℕ → L) : (L → E) →ₗ[ℝ] E where
  toFun := point A ω
  map_add' b c := by
    have h := series_limit hρ hl (affine_dist (b+c) hA) ω
    simp only [partial_add] at h
    exact tendsto_nhds_unique h ((series_limit hρ hl (affine_dist b hA) ω).add
      (series_limit hρ hl (affine_dist c hA) ω))
  map_smul' r b := by
    have h := series_limit hρ hl (affine_dist (r • b) hA) ω
    simp only [partial_smul] at h
    exact tendsto_nhds_unique h ((series_limit hρ hl (affine_dist b hA) ω).const_smul r)

include hρ hl hA

lemma code_bound (ω : ℕ → L) (b : L → E) :
    ‖code hρ hl hA ω b‖ ≤ ‖b‖ / (1-ρ) := by
  have hd := sub_pos.mpr hl
  have he := div_mul_cancel₀ ‖b‖ hd.ne'
  refine le_of_tendsto (series_limit hρ hl (affine_dist b hA) ω).norm
    (Eventually.of_forall fun n ↦ ?_)
  induction n generalizing ω with
  | zero =>
    change ‖(0:E)‖ ≤ _
    rw [norm_zero]
    positivity
  | succ n ih =>
    rw [partialPoint]
    refine (norm_add_le _ _).trans ((add_le_add (hA _ _) (norm_le_pi_norm b (ω 0))).trans ?_)
    have hh := mul_le_mul_of_nonneg_left (ih (fun k ↦ ω (k+1))) hρ
    linarith only [he,hh]

omit [CompleteSpace E] in
lemma code_rule [FiniteDimensional ℝ E] (ω : ℕ → L) (b : L → E) :
    point A ω b = A (ω 0) (point A (fun k ↦ ω (k+1)) b) + b (ω 0) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := coding_rule hρ hl (affine_dist b hA)
    (fun i ↦ (A i).continuous_of_finiteDimensional.add continuous_const) (ω 0)
    (fun k ↦ ω (k+1))
  rw [show Address.prepend (ω 0) (fun k ↦ ω (k+1)) = ω from funext (fun k ↦ by cases k <;> rfl)] at h
  exact h

end Linear

section Kick

open Address
variable {L E : Type*} [Fintype L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : L → E →ₗ[ℝ] E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖A i x‖ ≤ ρ * ‖x‖)
variable [CompleteSpace E] [FiniteDimensional ℝ E] {ω τ : ℕ → L}

def kick (i j : L) : E →ₗ[ℝ] (L → E) :=
  LinearMap.pi fun k ↦ if k = i then LinearMap.id else if k = j then -LinearMap.id else 0

omit [FiniteDimensional ℝ E] [CompleteSpace E] [Fintype L] in
lemma first_kick (i j : L) (x : E) : kick i j x i = x := by simp [kick]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [Fintype L] in
lemma other_kick {i j : L} (h : i ≠ j) (x : E) : kick i j x j = -x := by
  simp [kick,h.symm]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma kick_bound (i j : L) (x : E) : ‖kick i j x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  by_cases hi : k = i
  · subst k
    exact (congrArg norm (first_kick i j x)).le
  by_cases hj : k = j
  · subst k
    simp [kick,hi]
  simp [kick,hi,hj]

def margin (ρ : ℝ) := 2 - 2 * ρ / (1-ρ)

lemma margin_pos (h : ρ < 1/2) : 0 < margin ρ := by
  unfold margin
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < 1-ρ)]
  linarith

def response (hρ : 0 ≤ ρ) (hl : ρ < 1) (hA : ∀ i x, ‖A i x‖ ≤ ρ * ‖x‖)
    (ω τ : ℕ → L) :=
  (code hρ hl hA ω - code hρ hl hA τ).comp (kick (ω 0) (τ 0))

include hρ hl hA in
lemma remainder (ω : ℕ → L) (b : L → E) :
    ‖code hρ hl hA ω b - b (ω 0)‖ ≤ ρ * (‖b‖ / (1-ρ)) := by
  change ‖point A ω b - b (ω 0)‖ ≤ _
  rw [code_rule hρ hl hA,add_sub_cancel_right]
  exact (hA _ _).trans (mul_le_mul_of_nonneg_left (code_bound hρ hl hA _ _) hρ)

include hρ hl hA in
lemma response_bound (hne : ω 0 ≠ τ 0) (x : E) :
    margin ρ * ‖x‖ ≤ ‖response hρ hl hA ω τ x‖ := by
  let b := kick (ω 0) (τ 0) x
  let u := code hρ hl hA ω b
  let v := code hρ hl hA τ b
  have h₁ : ‖u - x‖ ≤ ρ * (‖x‖ / (1-ρ)) := by
    have h := remainder hρ hl hA ω b
    rw [show b (ω 0) = x from first_kick _ _ _] at h
    exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (kick_bound _ _ _) (sub_pos.mpr hl).le) hρ)
  have h₂ : ‖v - -x‖ ≤ ρ * (‖x‖ / (1-ρ)) := by
    have h := remainder hρ hl hA τ b
    rw [show b (τ 0) = -x from other_kick hne _] at h
    exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (kick_bound _ _ _) (sub_pos.mpr hl).le) hρ)
  have he := (norm_sub_le (u-v) ((u-x)-(v- -x))).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add h₁ h₂)))
  rw [show u-v-((u-x)-(v- -x)) = (2:ℝ) • x by rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
  change margin ρ * ‖x‖ ≤ ‖u-v‖
  unfold margin
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end Kick

section Right

open Address
variable {L E : Type*} [Fintype L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : L → E →ₗ[ℝ] E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖A i x‖ ≤ ρ * ‖x‖)
variable [CompleteSpace E] [FiniteDimensional ℝ E] {ω τ : ℕ → L}

include hρ hl hA

theorem right_inverse (hh : ρ < 1/2) (hne : ω 0 ≠ τ 0) :
    ∃ U : E →ₗ[ℝ] (L → E),
      (∀ x, point A ω (U x) - point A τ (U x) = x) ∧
      (∀ x, ‖x‖ ≤ margin ρ → ‖U x‖ ≤ 1) := by
  let T := response hρ hl hA ω τ
  have low (x : E) : margin ρ * ‖x‖ ≤ ‖T x‖ := response_bound hρ hl hA hne x
  have pos := margin_pos hh
  have hi : Function.Injective T := by
    intro x y h
    have hb := low (x-y)
    rw [map_sub,h,sub_self,norm_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hb pos))
  let U := LinearEquiv.ofBijective T ⟨hi,LinearMap.surjective_of_injective hi⟩
  refine ⟨(kick (ω 0) (τ 0)).comp U.symm.toLinearMap,fun x ↦ U.apply_symm_apply x,?_⟩
  intro x hx
  exact (kick_bound _ _ (U.symm x)).trans ((mul_le_mul_iff_right₀ pos).mp (by
    rw [mul_one]
    have ht : T (U.symm x) = x := U.apply_symm_apply x
    exact (low _).trans ((congrArg norm ht).trans_le hx)))

end Right

end Slices
end
