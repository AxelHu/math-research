import RestrictionMoments.PerfectMass

/-!
# From signed words on the circle to the real Gaussian upper moment
-/

namespace RestrictionMoments

noncomputable section
open Finset SemigroupLimits FourierEnvelopes
open scoped Classical

variable {A : Type*} [Fintype A] {k : A → ℤ} {w : A → ℂ}
    {n : ℕ} {S : Set ℤ} {R : Finset ℚ} {δ : ℝ}

theorem full_expansion (J : Type*) [Fintype J] [DecidableEq J] (d : A)
    (k : A → ℤ) (w : A → ℂ) :
    (poly k w)^(Fintype.card J) =
      ∑ x : J → A, term (∑ i, k (x i)) (∏ i, w (x i)) := by
  ext t
  have h := pinned_sum d (univ : Finset J) (fun _ : J => fun a => term (k a) (w a) t)
  rw [pinned_univ, prod_const, card_univ] at h
  simp only [ContinuousMap.pow_apply, poly, ContinuousMap.sum_apply]
  rw [← h]
  refine sum_congr rfl fun x _ => ?_
  rw [term_product k (fun _ : J => w), ContinuousMap.prod_apply]

theorem haar_word_mass (J : Type*) [Fintype J] [DecidableEq J] (d : A)
    (k : A → ℤ) (w : A → ℂ) :
    ‖avg ((poly k w)^Fintype.card J)‖ ≤ wordMass J k w := by
  rw [full_expansion J d, avg_sum, wordMass, sum_filter]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [term, avg_smul, avg_fourier]
  split <;> simp [norm_prod]

theorem signed_moment (d : A) (p : A → A)
    (hR : Ratios (2*n) S R) (h₀ : 0 ∈ S) (hk : ∀ a, k a ∈ S)
    (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k) (hp : ∀ a, k (p a) = -k a)
    (hs : ∀ a, ‖w (p a)‖ = ‖w a‖) (hw : (∑ a, ‖w a‖^2) = 1/2)
    (hδ : 0 ≤ δ) (hm : ∀ a, ‖w a‖ ≤ δ) :
    ‖avg ((poly k w)^(2*n))‖ ≤
      pairCost n + (2*(R.card : ℝ))^((2*n)^2)*δ := by
  let J := Fin (2*n)
  have hj : Fintype.card J = 2*n := Fintype.card_fin _
  have h := haar_word_mass J d k w
  rw [hj] at h
  apply (h.trans (cover_mass J k w)).trans
  apply add_le_add (perfect_mass d p hn hi hp hs hw hj)
  have ht := other_mass d hR h₀ hj.le hk hn hi
    (hw.le.trans (by norm_num)) hδ hm
  apply ht.trans (le_of_eq ?_)
  unfold FourierEnvelopes.Table
  simp only [Fintype.card_fun, Fintype.card_finset, Fintype.card_prod, Fintype.card_coe, hj]
  push_cast
  rw [← pow_mul, ← mul_pow, sq]

end
end RestrictionMoments
