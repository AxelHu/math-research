import RealMultipliers.GeometricMasks

/-! The padded rows used in the examples. Both versions have the prescribed
ordinary and cyclic counts. The leading term of the real derivative difference
has size at least a constant times L m r^(k-1), before the guard error. -/
noncomputable section

namespace RealMultipliers.Keys
open Masks Blocks Finset
variable {ι : Type*} {ℓ : ℕ} {S : Finset ℕ} {r b c : ℝ}

def padded (R F G : ι) (ℓ : ℕ) (S : Finset ℕ) (e : Bool) : List ι :=
  List.replicate (ℓ+3) R ++ batch R F G ℓ S e ++ List.replicate (ℓ+3) R

theorem padded_certificate (R F G : ι) (ℓ : ℕ) (S : Finset ℕ) :
    let u := padded R F G ℓ S false
    let v := padded R F G ℓ S true
    let L := 2 * 2^S.card
    u.length = 2*(ℓ+3) + (4*ℓ+9)*L ∧ Matched (ℓ+3) u v ∧ Swaps L u v := by
  intro u v L
  refine ⟨?_, (batch_matched R F G ℓ S).context _ _, (batch_swaps R F G ℓ S).context _ _⟩
  unfold u padded L
  rw [List.length_append, List.length_append, List.length_replicate, batch_length]
  omega

def leading (r b c : ℝ) (ℓ : ℕ) (S : Finset ℕ) (x : Key S) : ℝ :=
  let H := observable r b c (leftWeight b r ℓ S) (rightWeight c r S)
  if x.1 then 2 * H x.2 (fun i => !(x.2 i)) else -(2 * H x.2 x.2)

theorem leading_sum (r b c : ℝ) (ℓ : ℕ) (S : Finset ℕ) :
    (∑ x : Key S, leading r b c ℓ S x) = 2 * gain r b c ℓ S := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [leading, Bool.false_eq_true, if_false, if_true, sum_neg_distrib,
    ← mul_sum, gain]
  ring

theorem leading_lower (hr : 0 < r) (hs : r < 1) (hb : 0 < b) (hb' : b ≤ 1-r)
    (hc : 0 < c) (hc' : c ≤ 1-r) (hS : ∀ i : S, i.val < ℓ) :
    (2 * (2:ℝ)^S.card) * S.card * (b^2*(1-r)*c^2/16) * r^(ℓ+2) ≤
      ∑ x : Key S, leading r b c ℓ S x := by
  rw [leading_sum]
  linarith [gain_lower hr hs hb hb' hc hc' hS]

end RealMultipliers.Keys
