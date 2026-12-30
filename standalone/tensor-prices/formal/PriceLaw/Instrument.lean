module

public import PriceLaw.Broadcast
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Reducing a complex local instrument to equally priced broadcasts. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Law

universe u
variable {ι : Type u} [Fintype ι]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]


/-- This formulation includes sub-instruments. A local operation acts on
the full input, with the identity on the unmeasured sites. -/
def Instrument (A : ι → E →L[ℂ] F) : Prop :=
  ∀ v, ∑ i, ‖A i v‖^2 ≤ ‖v‖^2

def copies (A : ι → E →L[ℂ] F) (k : ι → ℕ) (z : ι → ℝ) :
    (Σ i, Fin (k i)) → E →L[ℂ] F :=
  fun j => ((√(z j.1))⁻¹ : ℝ) • A j.1

theorem Instrument.copies {A : ι → E →L[ℂ] F} (h : Instrument A)
    (k : ι → ℕ) (z : ι → ℝ) (hk : ∀ i, k i ≤ z i) :
    Instrument (Law.copies A k z) := by
  intro v
  rw [Fintype.sum_sigma]
  refine le_trans ?_ (h v)
  apply Finset.sum_le_sum
  intro i _
  have hz : 0 ≤ z i := (Nat.cast_nonneg _).trans (hk i)
  change (∑ _ : Fin (k i), ‖((√(z i))⁻¹ : ℝ) • A i v‖^2) ≤ _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, sq_sqrt hz,
    ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (mul_inv_le_one_of_le₀ (hk i) hz)

/-- Equal-price branches suffice. L specifies the real subspace of
operations which act at the measured site. -/
theorem strong_instrument {W lam p : ℝ} (hl : 0 < lam)
    (L : Submodule ℝ (E →L[ℂ] F)) {A : ι → E →L[ℂ] F}
    (hA : Instrument A) (hL : ∀ i, A i ∈ L) (v : E)
    (B : F → ℝ) (hB : ∀ y, 0 ≤ B y) (scale : ∀ (r : ℝ) y, B (r • y) = r^2 * B y)
    (broadcast : ∀ (J : Type u) [Fintype J] (n : ℕ) (K : J → E →L[ℂ] F),
      0 < n → 0 < Fintype.card J → Instrument K → (∀ j, K j ∈ L) →
      (∀ j, B (K j v) = (n:ℝ)⁻¹) →
      (W+lam/2) * log (Fintype.card J) - lam/2 * log n ≤
      p + W * log (Fintype.card J)) :
    (∑ i, B (A i v)) ≤ exp (2*p/lam) := by
  refine EqualBranches.strong (W := W) (x := fun i => B (A i v)) ?_ hl (fun _ => hB _)
  intro n k hn hk he
  let z := fun i => (n:ℝ) * B (A i v)
  have hcard : Fintype.card (Σ i, Fin (k i)) = ∑ i, k i := by
    simp [Fintype.card_sigma]
  rw [← hcard] at he ⊢
  refine broadcast _ n (copies A k z) hn he (hA.copies k z hk)
    (fun j => L.smul_mem _ (hL j.1)) ?_
  rintro ⟨i,j⟩
  have hpos : 0 < z i := (Nat.cast_pos.mpr ((Nat.zero_le j.val).trans_lt j.isLt)).trans_le (hk i)
  change B (((√(z i))⁻¹ : ℝ) • A i v) = _
  rw [scale, inv_pow, sq_sqrt hpos.le]
  have hb : B (A i v) ≠ 0 := (mul_ne_zero_iff.mp hpos.ne').2
  unfold z
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

end Law
end PhasePrices
