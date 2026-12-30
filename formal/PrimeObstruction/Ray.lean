import PrimeObstruction.FieldSum

/-! # Translation along a line and extraction of the linear coefficient -/

namespace PrimeObstruction

open Finset

variable {p : ℕ} [Fact p.Prime]

def shift (y : Point p) (v : Values p) : Values p := fun x => v (x+y)

/-- Linear coefficient in the reduced representative of the ray polynomial. -/
def rayD (w : Point p) (v : Values p) : Values p :=
  -∑ z : ZMod p, z⁻¹ • shift (z • w) v

/-- Twice the inverse of the sum of the identity and the shift. -/
def auxiliary (y : Point p) (v : Values p) : Values p :=
  ∑ i ∈ range p, (-1 : ZMod p)^i • shift ((i : ZMod p) • y) v

def twist (y : Point p) (v : Values p) : Values p := v - auxiliary y v

lemma twist_graph (hp : 2 < p) (y : Point p) (v : Values p) :
    shift y (v - twist y v) = v + twist y v := by
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  funext x
  let f (i : ℕ) := (-1 : ZMod p)^i * v (x + (i : ZMod p) • y)
  have hshift : ∀ i : ℕ, (-1 : ZMod p)^i * v (x+y+(i : ZMod p) • y) = -f (i+1) := by
    intro i
    simp [f, pow_succ, add_smul, add_assoc, add_comm y]
  have h : (∑ i ∈ range p, f i) - (∑ i ∈ range p, f (i+1)) = v x + v x := by
    have he := (sum_range_succ f p).symm.trans (sum_range_succ' f p)
    have h₀ : f 0 = v x := by simp [f]
    have h₁ : f p = -v x := by simp [f, hpodd.neg_one_pow]
    rw [h₀,h₁] at he
    linear_combination he
  have haux : auxiliary y v x = ∑ i ∈ range p, f i := by
    simp [auxiliary, sum_apply, shift, f]
  have haux' : auxiliary y v (x+y) = -∑ i ∈ range p, f (i+1) := by
    simp only [auxiliary, sum_apply, Pi.smul_apply, smul_eq_mul, shift,
      hshift, sum_neg_distrib]
  simp only [twist, shift, Pi.sub_apply, Pi.add_apply, haux, haux']
  linear_combination h

lemma shift_scale_sum (hp : 2 < p) (w : Point p) (v : Values p) (c : ZMod p) :
    ∑ z : ZMod p, z⁻¹ • shift (c • z • w) v =
      c • ∑ z : ZMod p, z⁻¹ • shift (z • w) v := by
  by_cases hc : c = 0
  · simp [hc, ← sum_smul, sum_field_inv hp]
  rw [smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ ?_
  intro z
  change z⁻¹ • shift (c • z • w) v = c • ((c*z)⁻¹ • shift ((c*z) • w) v)
  rw [smul_smul, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma alternating_linear (hp : 2 < p) :
    2 * ∑ i ∈ range p, (-1 : ZMod p)^i * i = -1 := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have hsum : ∀ n : ℕ, 2 * (∑ i ∈ range n, (-1 : ZMod p)^i) =
      1 - (-1 : ZMod p)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hs := hsum p
  rw [hodd.neg_one_pow] at hs
  have h₁ : (∑ i ∈ range p, (-1 : ZMod p)^i) = 1 := by
    apply mul_left_cancel₀ (two_ne hp)
    rw [hs]
    ring
  let f (i : ℕ) := (-1 : ZMod p)^i * i
  have hf : ∀ i : ℕ, f (i+1) = -(f i) - (-1 : ZMod p)^i := by
    intro i
    simp only [f, pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  have he := (sum_range_succ f p).symm.trans (sum_range_succ' f p)
  simp only [hf, sum_sub_distrib, sum_neg_distrib, h₁] at he
  have h₀ : f 0 = 0 := by simp [f]
  have hₚ : f p = 0 := by simp [f]
  rw [h₀,hₚ] at he
  change 2 * ∑ i ∈ range p, f i = -1
  linear_combination he

lemma twist_sum (hp : 2 < p) (w : Point p) (v : Values p) :
    (2 : ZMod p) • ∑ z : ZMod p, z⁻¹ • twist (z • w) v = -rayD w v := by
  simp only [twist, auxiliary, smul_sub, sum_sub_distrib, ← sum_smul,
    sum_field_inv hp, zero_smul, zero_sub, smul_sum, rayD, neg_neg]
  rw [sum_comm]
  simp only [smul_comm (_ : ZMod p) ((-1 : ZMod p)^_), ← smul_sum]
  simp only [shift_scale_sum hp, smul_smul ((-1 : ZMod p)^_) (_ : ZMod p), ← sum_smul]
  rw [smul_neg, smul_smul, alternating_linear hp, neg_one_smul, neg_neg]

end PrimeObstruction
