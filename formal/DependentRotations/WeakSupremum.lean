import DependentRotations.WeakFourth
import DependentRotations.Supremum

/-!
# The supremum in the weak fourth variation inequality

A partition with repeated endpoints is allowed. No bound on the dyadic
depth is part of the definition. The ordinary quadratic variation is
used only to prove finiteness of this supremum.
-/

noncomputable section
namespace DependentRotations

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} {x : ℕ → E} {B : ℝ}

def fourthValues (N : ℕ) (x : ℕ → E) : Set ℝ :=
  {s | ∃ (d : ℕ) (t : ℕ → ℕ), t 0 = 0 ∧ Monotone t ∧ t (2^d) ≤ N ∧
    s = energy (x ∘ t) (2^d) / Real.sqrt 2 ^ d}

def fourthVariation (N : ℕ) (x : ℕ → E) : ℝ := Real.sqrt (sSup (fourthValues N x))

theorem fourth_initial (N : ℕ) (x : ℕ → E) : ‖x 0‖^2 ∈ fourthValues N x :=
  ⟨0, fun _ => 0, rfl, monotone_const, Nat.zero_le _, by simp [energy]⟩

theorem fourth_nonempty (N : ℕ) (x : ℕ → E) : (fourthValues N x).Nonempty :=
  ⟨_, fourth_initial N x⟩

theorem fourthLE_iff_upper : FourthLE N x B ↔ B ∈ upperBounds (fourthValues N x) := by
  constructor
  · intro hx s hs
    obtain ⟨d,t,hz,ht,hn,rfl⟩ := hs
    apply (div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2 ^ d)).mpr
    rw [mul_comm B]
    exact hx d t hz ht hn
  · intro hb d t hz ht hn
    have h := hb (show energy (x ∘ t) (2^d) / Real.sqrt 2 ^ d ∈ fourthValues N x from
      ⟨d,t,hz,ht,hn,rfl⟩)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2 ^ d), mul_comm B] at h
    exact h

theorem fourth_bdd (N : ℕ) (x : ℕ → E) : BddAbove (fourthValues N x) := by
  refine ⟨(variation N x)^2, fourthLE_iff_upper.mp ?_⟩
  intro d t hz ht hn
  exact (variation_sq_bound N x _ t hz ht hn).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ fourth_scale))

theorem fourth_sq (N : ℕ) (x : ℕ → E) :
    fourthVariation N x ^ 2 = sSup (fourthValues N x) :=
  Real.sq_sqrt ((sq_nonneg _).trans (le_csSup (fourth_bdd N x) (fourth_initial N x)))

theorem fourth_nonneg (N : ℕ) (x : ℕ → E) : 0 ≤ fourthVariation N x :=
  Real.sqrt_nonneg _

theorem fourthLE_iff : FourthLE N x B ↔ fourthVariation N x ^ 2 ≤ B := by
  rw [fourth_sq, fourthLE_iff_upper]
  exact ⟨fun h => csSup_le (fourth_nonempty N x) (fun _ hs => h hs),
    fun h _ hs => (le_csSup (fourth_bdd N x) hs).trans h⟩

theorem fourth_sq_bound (N : ℕ) (x : ℕ → E) :
    FourthLE N x (fourthVariation N x ^ 2) := fourthLE_iff.mpr le_rfl

theorem FourthLE.variation_le (hx : FourthLE N x (B^2)) (hb : 0 ≤ B) :
    fourthVariation N x ≤ B := le_of_sq_le_sq (fourthLE_iff.mp hx) hb

theorem fourth_const (N : ℕ) (v : E) :
    fourthVariation N (fun _ => v) = ‖v‖ := by
  apply le_antisymm
  · exact FourthLE.variation_le (dyadic_const fourth_scale N v) (norm_nonneg v)
  · exact le_of_sq_le_sq (DyadicLE.first (fourth_sq_bound N (fun _ => v))) (fourth_nonneg _ _)

theorem fourth_adjacent (N : ℕ) (x : ℕ → E) :
    ∑ i ∈ Finset.range N, ‖x (i+1)-x i‖^2 ≤ 2*Real.sqrt N*fourthVariation N x ^ 2 := by
  rcases N.eq_zero_or_pos with h|h
  · simp [h]
  exact (fourth_sq_bound N x).adjacent h

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] {P Q : ℕ → E →L[𝕜] E}

theorem Chain.fourth_variation (hp : Chain N P) (x : ℕ → E) :
    fourthVariation N (fun i => P i (x i)) ≤ 8*fourthVariation N x := by
  have h := hp.fourth (fourth_sq_bound N x)
  rw [← mul_pow] at h
  exact h.variation_le (mul_nonneg (by norm_num) (fourth_nonneg N x))

theorem projection_fourth_variation (U : ℕ → Submodule 𝕜 E)
    [∀ i, (U i).HasOrthogonalProjection]
    (h : (∀ i j, i ≤ j → j ≤ N → U i ≤ U j) ∨
         (∀ i j, i ≤ j → j ≤ N → U j ≤ U i)) (x : ℕ → E) :
    fourthVariation N (fun i => (U i).starProjection (x i)) ≤ 8*fourthVariation N x :=
  (chain_of_nested U h).fourth_variation x

theorem Chain.fourth_alternating_variation (hp : Chain N P) (hq : Chain N Q)
    (k : ℕ) (x : ℕ → E) :
    fourthVariation N (fun i => ((P i * Q i)^k) (x i)) ≤ 8^(2*k)*fourthVariation N x := by
  have h := hp.fourth_alternating hq (fourth_sq_bound N x) k
  rw [show 4*k = 2*k*2 by omega, pow_mul, ← mul_pow] at h
  exact h.variation_le (mul_nonneg (by positivity) (fourth_nonneg N x))

end DependentRotations
