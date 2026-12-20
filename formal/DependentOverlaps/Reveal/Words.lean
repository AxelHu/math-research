import DependentOverlaps.Reveal.Pairwise

/-!
Two quasi-Bernoulli cuts give a uniform one-slot minorization by C⁻⁴.
One may fix a finite exterior or sum over arbitrary admissible exteriors.
No independence among the slots is assumed.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

variable {β ι α : Type*}

/-- Only the finite-word inequalities are needed. -/
structure Quasi (P : List β → ℝ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  nonneg : ∀ w, 0 ≤ P w
  lower : ∀ u v, P u * P v ≤ C * P (u ++ v)
  upper : ∀ u v, P (u ++ v) ≤ C * P u * P v

namespace Quasi

variable {P : List β → ℝ} {C : ℝ} (h : Quasi P C)

include h

theorem triple (u w v : List β) :
    P u * P w * P v ≤ C^2 * P (u ++ w ++ v) ∧
    P (u ++ w ++ v) ≤ C^2 * (P u * P w * P v) := by
  have hC := zero_le_one.trans h.one_le
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right (h.lower u w) (h.nonneg v)
    have h₂ := mul_le_mul_of_nonneg_left (h.lower (u ++ w) v) hC
    linarith only [h₁,h₂]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.upper u w) hC)
    (h.nonneg v)
  linarith only [h.upper (u ++ w) v,h₁]

theorem replace (u v b c : List β) :
    (C^4)⁻¹ * P b * P (u ++ c ++ v) ≤ P c * P (u ++ b ++ v) := by
  have hC := zero_lt_one.trans_le h.one_le
  rw [mul_assoc]
  apply (inv_mul_le_iff₀ (pow_pos hC 4)).mpr
  have h₁ := mul_le_mul_of_nonneg_left (h.triple u c v).2 (h.nonneg b)
  have h₂ := mul_le_mul_of_nonneg_left (h.triple u b v).1
    (mul_nonneg (sq_nonneg C) (h.nonneg c))
  linarith only [h₁,h₂]

variable [DecidableEq ι]

/-- A context is allowed to depend on every other slot, but it is the
same for all replacements of the slot under consideration. -/
theorem pair {w : (ι → α) → List β} {spell : α → List β}
    (hctx : ∀ i x, ∃ u v, ∀ b, w (Function.update x i b) = u ++ spell b ++ v) :
    PairBound (fun x => P (w x)) (fun b => P (spell b)) (C^4)⁻¹ := by
  intro i x b c
  obtain ⟨u,v,he⟩ := hctx i x
  dsimp only
  rw [he b, he c]
  exact h.replace u v _ _

theorem pair_sum {κ : Type*} {t : Finset κ} {a : κ → ℝ}
    {w : κ → (ι → α) → List β} {spell : α → List β}
    (ha : ∀ z ∈ t, 0 ≤ a z)
    (hctx : ∀ z ∈ t, ∀ i x, ∃ u v, ∀ b, w z (Function.update x i b) = u ++ spell b ++ v) :
    PairBound (fun x => ∑ z ∈ t, a z * P (w z x)) (fun b => P (spell b)) (C^4)⁻¹ :=
  PairBound.mixture (f := fun z x => P (w z x)) ha fun z hz => h.pair (hctx z hz)

variable [Fintype ι] [Fintype α] [Nonempty α] [DecidableEq α]

theorem random_reveal_words {κ : Type*} {t : Finset κ} {a : κ → ℝ}
    {w : κ → (ι → α) → List β} {spell : α → List β} {e : Finset (ι → α)}
    {γ : ℝ} {L : ℕ}
    (ha : ∀ z ∈ t, 0 ≤ a z)
    (hctx : ∀ z ∈ t, ∀ i x, ∃ u v, ∀ b, w z (Function.update x i b) = u ++ spell b ++ v)
    (hZ : 0 < ∑ x, ∑ z ∈ t, a z * P (w z x)) (hq : ∑ b, P (spell b) = 1)
    (hg : 0 < γ)
    (hs : ∀ u x, (∑ y ∈ fiber e u x, ∏ i ∈ u, P (spell (y i))) ≤ (2 : ℝ)^(-γ * u.card))
    (hL : 2 * bits (Fintype.card α) + bitRate (C^4)⁻¹ γ ≤
      (L : ℝ) * bitRate (C^4)⁻¹ γ) :
    (∑ x ∈ e, ∑ z ∈ t, a z * P (w z x)) / (∑ x, ∑ z ∈ t, a z * P (w z x)) ≤
      (2 : ℝ)^(-(bitRate (C^4)⁻¹ γ * Fintype.card ι / (2 : ℝ)^(L+1))) := by
  have hC := zero_lt_one.trans_le h.one_le
  have hn (x) : 0 ≤ ∑ z ∈ t, a z * P (w z x) :=
    sum_nonneg fun z hz => mul_nonneg (ha z hz) (h.nonneg _)
  exact (h.pair_sum ha hctx).exponential hn hZ (fun _ => h.nonneg _) hq
    (inv_pos.mpr (pow_pos hC 4)) (inv_le_one_of_one_le₀ (one_le_pow₀ h.one_le)) hg hs hL

end Quasi
end DependentOverlaps.Reveal
