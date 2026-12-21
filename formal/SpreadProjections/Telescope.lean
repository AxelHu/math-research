import SpreadProjections.Tilt
import SpreadProjections.Entropy

/-! Support and pointwise products for the forward change of measure. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections

namespace Tilt

variable {Ω H : Type*} [Fintype Ω] {J : ℕ} (D : Tilt Ω H J)

def penalty (i : ℕ) (x : Ω) := 2 - D.U i x / D.A i x

def stable (ε : ℝ) (i : ℕ) (x : Ω) : Prop :=
  0 < D.A i x ∧ D.A i x - D.U i x ≤ ε * D.A i x

def unstable (ε : ℝ) (i : ℕ) (x : Ω) : Prop := ¬ D.stable ε i x

theorem penalty_eq (i : ℕ) (x : Ω) (ha : 0 < D.A i x) :
    D.penalty i x = D.denom i x / D.A i x := by
  rw [penalty, denom]
  field_simp

theorem penalty_ge {i} (hi : i < J) {x} (ha : 0 < D.A i x) : 1 ≤ D.penalty i x := by
  rw [D.penalty_eq i x ha, le_div_iff₀ ha, one_mul]
  exact D.denom_ge hi x

theorem unstable_penalty {i : ℕ} {x : Ω} {ε : ℝ} (ha : 0 < D.A i x)
    (hu : D.unstable ε i x) : 1 + ε ≤ D.penalty i x := by
  have h : ε * D.A i x < D.A i x - D.U i x := lt_of_not_ge fun h => hu ⟨ha,h⟩
  rw [D.penalty_eq i x ha, le_div_iff₀ ha, denom]
  linarith

/-- On a positive tilted path every previous A is strictly positive, even
though the original law may charge paths with identically zero energy. -/
theorem telescope {n} (hn : n ≤ J) {x} (hw : 0 < D.weight n x) :
    D.E x ∧ (∀ i ≤ n, 0 < D.A i x) ∧
      D.weight n x * (∏ i ∈ range n, D.penalty i x) = D.A n x := by
  induction n with
  | zero =>
    by_cases he : D.E x
    · simp only [weight, prod_range_zero, mul_one, start, if_pos he] at hw ⊢
      exact ⟨he,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact hw,trivial⟩
    · simp [weight,start,he] at hw
  | succ n ih =>
    have hi : n < J := hn
    have hp : 0 < D.weight n x := by
      refine lt_of_le_of_ne (D.weight_nonneg hi.le x) ?_
      intro he
      rw [weight_succ, ← he,zero_mul] at hw
      exact hw.false
    obtain ⟨he,hp',ht⟩ := ih hi.le hp
    have ha := hp' n le_rfl
    have hd := ha.trans_le (D.denom_ge hi x)
    have hs : 0 < D.A (n+1) x := by
      refine lt_of_le_of_ne (D.A_nonneg _ hn x) ?_
      intro hz
      rw [weight_succ, factor, if_neg hd.ne', ← hz, zero_div, mul_zero] at hw
      exact hw.false
    refine ⟨he,fun i h => ?_,?_⟩
    · rcases h.eq_or_lt with rfl | hi'
      · exact hs
      · exact hp' i (Nat.le_of_lt_succ hi')
    · rw [weight_succ,prod_range_succ,mul_mul_mul_comm,ht,D.penalty_eq n x ha,
        factor,if_neg hd.ne']
      field_simp

theorem weight_bound {B : ℝ} {x} (hb : D.A J x ≤ B) : D.weight J x ≤ B := by
  rcases (D.weight_nonneg le_rfl x).eq_or_lt with hw|hw
  · rw [← hw]
    exact (D.terminal x).trans hb
  obtain ⟨_,ha,ht⟩ := D.telescope le_rfl hw
  have h : 1 ≤ ∏ i ∈ range J, D.penalty i x := by
    refine one_le_prod fun i hi => ?_
    exact D.penalty_ge (mem_range.mp hi) (ha i (mem_range.mp hi).le)
  exact (le_mul_of_one_le_right hw.le h).trans (ht.le.trans hb)

variable [Fintype H] (hd : 0 < D.delta)

theorem positive_path {x} (hx : 0 < (D.law hd).w x) : 0 < D.μ.w x ∧ 0 < D.weight J x := by
  change 0 < D.μ.w x * D.weight J x / D.delta at hx
  rw [lt_div_iff₀ hd, zero_mul] at hx
  rcases mul_pos_iff.mp hx with h|h
  · exact h
  · exact absurd h.1 (D.μ.nonneg x).not_gt

theorem ac : (D.law hd).Dominated D.μ := fun _ hx => (D.positive_path hd hx).1

theorem supported {x} (hx : 0 < (D.law hd).w x) : D.E x :=
  (D.telescope le_rfl (D.positive_path hd hx).2).1

theorem density_telescope {x} (hx : 0 < (D.law hd).w x) :
    (D.law hd).w x / D.μ.w x * (∏ i ∈ range J, D.penalty i x) = D.A J x / D.delta := by
  obtain ⟨hp,hw⟩ := D.positive_path hd hx
  rw [← (D.telescope le_rfl hw).2.2]
  change (D.μ.w x * D.weight J x / D.delta) / D.μ.w x * _ = _
  field_simp

theorem mass_control {B : ℝ} (hb : ∀ x, D.A J x ≤ B) (S : Ω → Prop) :
    (D.law hd).mass S ≤ B / D.delta * D.μ.mass S := by
  unfold Law.mass
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : S x
  · simp only [if_pos h]
    change D.μ.w x * D.weight J x / D.delta ≤ _
    rw [div_mul_eq_mul_div, mul_comm B]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (D.weight_bound (hb x)) (D.μ.nonneg x)) hd.le
  · simp [h]

end Tilt

end SpreadProjections
