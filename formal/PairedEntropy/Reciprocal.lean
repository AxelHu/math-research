import PairedEntropy.Pivot

/-! The reciprocal widths are charged before recursion. Residual scalar errors at most double. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {E I K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {U : Submodule ℝ E} {S : Finset I} {T : Finset K} {x : I → E} {y : K → E}
  {M P B : ℝ}

theorem residual_pair {e : E} (he : ‖e‖ = 1) (hb : 0 ≤ B)
    (D : Pairing U S T x y M P B)
    {S' : Finset I} {T' : Finset K} (hs : S' ⊆ S) (ht : T' ⊆ T) (hu : e ∈ U)
    {Q : ℝ} (hq : ∀ i ∈ S', ∀ j ∈ T', B * |⟪e,x i⟫| * |⟪e,y j⟫| ≤ Q) :
    Pairing (cut U e) S' T' (fun i => remove e (x i)) (fun j => remove e (y j)) M (P+Q) B := by
  refine ⟨fun i hi => ⟨residual_mem hu he (D.left i (hs hi)).1,
    (residual_norm he _).trans (D.left i (hs hi)).2⟩,
    fun j hj => ⟨residual_mem hu he (D.right j (ht hj)).1,
      (residual_norm he _).trans (D.right j (ht hj)).2⟩,?_⟩
  intro i hi j hj
  rw [residual_inner he]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hb).trans
  rw [mul_add,abs_mul,←mul_assoc]
  exact add_le_add (D.scalar i (hs hi) j (ht hj)) (hq i hi j hj)

def factor (M P : ℝ) := 4*(1+2*M+P)

theorem axis_cost {e : E} {σ τ : ℝ} (hb : 1 ≤ B) (W : Widths U S T x y M P B e σ τ) :
    (2*(1+B*σ))*(2*(1+B*τ)) ≤ factor M P*B := by
  have h := zero_le_one.trans hb
  unfold factor
  linarith only [hb,mul_le_mul_of_nonneg_left W.first_le h,
    mul_le_mul_of_nonneg_left W.second_le h,mul_le_mul_of_nonneg_left W.pair h]

theorem select_axes {e : E} {σ τ : ℝ} (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : 1 ≤ B) (D : Pairing U S T x y M P B) (W : Widths U S T x y M P B e σ τ) :
    ∃ S' : Finset I, ∃ T' : Finset K, S' ⊆ S ∧ T' ⊆ T ∧ S'.Nonempty ∧ T'.Nonempty ∧
      (S.card:ℝ)*T.card ≤ factor M P*B*((S'.card:ℝ)*T'.card) ∧
      (∀ i ∈ S', ∀ j ∈ S', B*|⟪e,x i⟫-⟪e,x j⟫| ≤ 1) ∧
      (∀ i ∈ T', ∀ j ∈ T', B*|⟪e,y i⟫-⟪e,y j⟫| ≤ 1) ∧
      Pairing (cut U e) S' T' (fun i => remove e (x i)) (fun j => remove e (y j)) M (P+P) B := by
  have h := zero_le_one.trans hb
  obtain ⟨S',ha,h₁,h₂,h₃⟩ := scalar_bin hs _ h W.first_pos W.first
  obtain ⟨T',hc,h₄,h₅,h₆⟩ := scalar_bin ht _ h W.second_pos W.second
  refine ⟨S',T',ha,hc,h₁,h₄,?_,h₃,h₆,?_⟩
  · have hcard := mul_le_mul h₂ h₅ (Nat.cast_nonneg (α:=ℝ) T.card)
      (le_trans (Nat.cast_nonneg (α:=ℝ) S.card) h₂)
    rw [mul_mul_mul_comm,mul_comm ((S'.card:ℝ)*T'.card)] at hcard
    exact hcard.trans (mul_le_mul_of_nonneg_right (axis_cost hb W) (by positivity))
  · apply residual_pair W.unit h D ha hc W.mem
    intro i hi j hj
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (W.first i (ha hi)) h) (W.second j (hc hj))
      (abs_nonneg _) (mul_nonneg h W.first_pos)).trans W.pair

end PairedEntropy
