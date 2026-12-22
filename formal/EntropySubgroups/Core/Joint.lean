import EntropySubgroups.Information.Condition

/-!
# Entropy recovered from separating coordinates

The tuple may be empty. Only collisions on the support of the conditioned
law matter, and no injectivity outside that support is assumed.
-/

noncomputable section

open Finset EntropyIncrements.Gauss

namespace EntropySubgroups.Core

variable {Ω Ξ G T : Type*} [Fintype Ω] [Fintype Ξ]

/-- Subadditivity for a tuple of functions on the same finite label law. -/
theorem entropy_tuple_le (v : Ξ → ℝ) (hv : ∀ i, 0 < v i) (ht : ∑ i, v i = 1)
    {r : ℕ} (Z : Fin r → Ξ → T) :
    discreteEntropy v (fun a i => Z i a) ≤ ∑ i, discreteEntropy v (Z i) := by
  induction r with
  | zero =>
    classical
    have h (a b : Ξ) : (fun i => Z i a) = (fun i => Z i b) := funext fun i => Fin.elim0 i
    have ha (a) : discreteAtom v (fun b i => Z i b) a = 1 := by
      simp only [discreteAtom, if_pos (h _ _), ht]
    simp [discreteEntropy, ha]
  | succ r ih =>
    let tail (a : Ξ) (i : Fin r) := Z i.succ a
    have hsplit : discreteEntropy v (fun a i => Z i a) ≤
        discreteEntropy v (fun a => (Z 0 a, tail a)) := by
      apply discreteEntropy_le_of_fibres _ _ _ hv
      intro a b h
      have hh := Prod.mk.inj h
      funext i
      exact Fin.cases hh.1 (fun j => congrFun hh.2 j) i
    rw [Fin.sum_univ_succ]
    exact hsplit.trans ((discreteEntropy_joint_le v (Z 0) tail hv ht).trans
      (add_le_add_right (ih (fun i => Z i.succ)) _))

variable [AddCommGroup G]

/-- A tuple that separates cosets on A bounds the quotient entropy of
any law supported on A. -/
theorem entropy_quotient_le (v : Ξ → ℝ) (W : Ξ → G)
    (hv : ∀ i, 0 < v i) (ht : ∑ i, v i = 1)
    {A : Finset G} (hW : ∀ i, W i ∈ A)
    (V : AddSubgroup G) {r : ℕ} (χ : Fin r → G →+ AddCircle (1 : ℝ))
    (hsep : ∀ a ∈ A, ∀ c ∈ A, (∀ i, χ i a = χ i c) → a-c ∈ V) :
    discreteEntropy v (QuotientAddGroup.mk' V ∘ W) ≤
      ∑ i, discreteEntropy v (χ i ∘ W) := by
  refine le_trans ?_ (entropy_tuple_le v hv ht (fun i => χ i ∘ W))
  apply discreteEntropy_le_of_fibres _ _ _ hv
  intro a b heq
  exact QuotientAddGroup.eq_iff_sub_mem.mpr
    (hsep _ (hW a) _ (hW b) (fun i => congrFun heq i))

/-- The cost of conditioning the noise includes the information in the
conditioning event. The gain bound here is 2K+2, including that cost. -/
theorem projected_entropy_le [DecidableEq G] (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (A : Finset G) (hA : 1/2 ≤ ∑ i, if Y i ∈ A then w i else 0)
    (V : AddSubgroup G) {r : ℕ} (χ : Fin r → G →+ AddCircle (1 : ℝ))
    (hsep : ∀ a ∈ A, ∀ c ∈ A, (∀ i, χ i a = χ i c) → a-c ∈ V)
    {L : ℝ} (hlow : ∀ i, discreteEntropy w (χ i ∘ Y) ≤ L) :
    discreteEntropy w (QuotientAddGroup.mk' V ∘ Y) ≤ 2 * doubling w Y + 2 + r * (2 * L) := by
  obtain ⟨I, inst, v, W, hv, ht, hW, hg, hf⟩ := condition_half w Y hw hs A
    (by rw [sum_filter]; exact hA)
  have hpoint (i) : discreteEntropy v (χ i ∘ W) ≤ 2 * L :=
    (hf (χ i)).trans (mul_le_mul_of_nonneg_left (hlow i) (by norm_num))
  have hr := sum_le_card_nsmul univ (fun i => discreteEntropy v (χ i ∘ W)) _ (fun i _ => hpoint i)
  rw [nsmul_eq_mul, card_univ, Fintype.card_fin] at hr
  exact (entropy_project_le_gain w v Y W hw hs hv ht (QuotientAddGroup.mk' V)).trans
    (add_le_add hg ((entropy_quotient_le v W hv ht hW V χ hsep).trans hr))

end EntropySubgroups.Core
