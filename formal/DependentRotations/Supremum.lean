import DependentRotations.Amplify

/-!
The literal supremum over strictly increasing partitions ending at N.
This file relates the user-facing quantity to the squared estimates.
-/

noncomputable section
namespace DependentRotations
open Finset

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} {x : ℕ → E}

def partitionValues (N : ℕ) (x : ℕ → E) : Set ℝ :=
  {r | ∃ (m : ℕ) (t : ℕ → ℕ), t 0 = 0 ∧ StrictMono t ∧ t m = N ∧
    r = Real.sqrt (energy (x ∘ t) m)}

def variation (N : ℕ) (x : ℕ → E) : ℝ := sSup (partitionValues N x)

theorem partitionValues_nonempty (N : ℕ) (x : ℕ → E) :
    (partitionValues N x).Nonempty :=
  ⟨_,N,id,rfl,strictMono_id,rfl,rfl⟩

theorem partitionValues_bdd (N : ℕ) (x : ℕ → E) :
    BddAbove (partitionValues N x) := by
  let M := ∑ i ∈ range (N+1), ‖x i‖ ^ 2
  have hM : 0 ≤ M := by unfold M; positivity
  have hval : ∀ i ≤ N, ‖x i‖^2 ≤ M := by
    intro i hi
    exact single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨Real.sqrt (M + (N:ℝ)*(4*M)), ?_⟩
  rintro _ ⟨m,t,h0,ht,hN,rfl⟩
  have hm : m ≤ N := (ht.id_le m).trans hN.le
  apply Real.sqrt_le_sqrt
  unfold energy
  refine add_le_add (hval _ (h0.le.trans (Nat.zero_le _))) ?_
  calc
    _ ≤ ∑ _i ∈ range m, 4*M := by
      refine sum_le_sum ?_
      intro i hi
      have hi' := mem_range.mp hi
      have h₁ := hval _ ((ht.monotone hi'.le).trans hN.le)
      have h₂ := hval _ ((ht.monotone hi').trans hN.le)
      have h := weighted_sq (x (t (i+1))) (-x (t i)) (by norm_num : (0:ℝ) ≤ 1)
      simp only [← sub_eq_add_neg, norm_neg] at h
      simp only [Function.comp_apply]
      linarith
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

theorem variation_nonneg (N : ℕ) (x : ℕ → E) : 0 ≤ DependentRotations.variation N x := by
  obtain ⟨r,hr⟩ := partitionValues_nonempty N x
  refine le_trans ?_ (le_csSup (partitionValues_bdd N x) hr)
  obtain ⟨m,t,_,_,_,rfl⟩ := hr
  exact Real.sqrt_nonneg _

theorem variation_sq_bound (N : ℕ) (x : ℕ → E) :
    VariationLE N x ((DependentRotations.variation N x)^2) := by
  rw [variationLE_iff]
  intro m t hz ht hN
  have h : Real.sqrt (energy (x ∘ t) m) ≤ DependentRotations.variation N x :=
    le_csSup (partitionValues_bdd N x) ⟨m,t,hz,ht,hN,rfl⟩
  have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by unfold energy; positivity)] at h'
  exact h'

theorem VariationLE.variation_le {b : ℝ} (hx : VariationLE N x (b^2)) (hb : 0 ≤ b) :
    DependentRotations.variation N x ≤ b := by
  refine csSup_le (partitionValues_nonempty N x) ?_
  rintro _ ⟨m,t,hz,ht,hN,rfl⟩
  exact (Real.sqrt_le_sqrt (hx m t hz ht.monotone hN.le)).trans (Real.sqrt_sq hb).le

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]
variable {P Q : ℕ → E →L[𝕜] E}

theorem Chain.variation_le (hp : Chain N P) (x : ℕ → E) :
    DependentRotations.variation N (fun i => P i (x i)) ≤ variationFactor N * DependentRotations.variation N x := by
  have h := hp.variation (variation_sq_bound N x)
  rw [← mul_pow] at h
  exact h.variation_le (mul_nonneg (variationFactor_nonneg N) (variation_nonneg N x))

theorem projection_variation (U : ℕ → Submodule 𝕜 E)
    [∀ i, (U i).HasOrthogonalProjection]
    (h : (∀ i j, i ≤ j → j ≤ N → U i ≤ U j) ∨
         (∀ i j, i ≤ j → j ≤ N → U j ≤ U i)) (x : ℕ → E) :
    DependentRotations.variation N (fun i => (U i).starProjection (x i)) ≤
      (3 + (Nat.clog 2 (N+1) : ℝ)) * DependentRotations.variation N x :=
  ((chain_of_nested U h).variation_le x).trans
    (mul_le_mul_of_nonneg_right (manuscript_factor N) (variation_nonneg N x))

theorem Chain.alternating_variation (hp : Chain N P) (hq : Chain N Q)
    (k : ℕ) (x : ℕ → E) :
    DependentRotations.variation N (fun i => ((P i * Q i)^k) (x i)) ≤
      variationFactor N ^ (2*k) * DependentRotations.variation N x := by
  have h := hp.alternating hq (variation_sq_bound N x) le_rfl k
  rw [show 4*k = 2*k*2 by omega, pow_mul, ← mul_pow] at h
  exact h.variation_le
    (mul_nonneg (pow_nonneg (variationFactor_nonneg N) _) (variation_nonneg N x))

end DependentRotations
