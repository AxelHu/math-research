import EntropySubgroups.Orders.IID
import EntropySubgroups.Orders.Relative
import EntropyIncrements.IIDPower

/-!
# Mean entropy gain on deleting one input

The laws can differ. There is no dependence of the error term on the
number of inputs. A bound at the output is enough for this result.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss
namespace EntropySubgroups

private theorem mean_exp {n : ℕ} {δ : ℝ} (D : Fin (n+1) → ℝ)
    (hδ : ∑ i, D i = ((n:ℝ)+1) * δ) :
    ((n:ℝ)+1) * exp (-(2*δ)) ≤ ∑ i, exp (-(2*D i)) := by
  have h (i : Fin (n+1)) :
      ((-(2*D i)+2*δ)+1)*exp (-(2*δ)) ≤ exp (-(2*D i)) := by
    have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2*D i)+2*δ))
      (exp_pos (-(2*δ))).le
    rwa [← exp_add, add_neg_cancel_right] at hi
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum,
    hδ, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_add_one] at ht
  linarith only [ht]

theorem mean_deletion {n : ℕ} (hn : 0 < n) {Ω : Fin (n+1) → Type*}
    {G : Type*} [AddCommGroup G] {w : ∀ i, Ω i → ℝ}
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (X : ∀ i, Ω i → G) {d δ : ℝ}
    (hδ : (∑ i, deficit w X (univ.erase i)) = ((n:ℝ)+1) * δ)
    (hd : Away (weight w) (Cover.Y X) (d-δ/2)) :
    log (1+1/(n:ℝ))/2 * (1-incrementLoss d) ≤ δ := by
  let K := countableDoubling (weight w) (Cover.Y X)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hk : 0 ≤ K := doubling_nonnegative hw hs he X
  have hb := Orders.countableDoubling_le_sum_deficit hw hs he X
  rw [hδ] at hb
  apply entropy_step hn' hk hb
  have hp := packing hw hs he X (fun i => univ.erase i)
    (fun _ => 1/(n:ℝ)) (fun _ => by positivity) (deletion_packing hn) hd
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one] at hp
  have h := (mul_le_mul_of_nonneg_left
    (mean_exp (fun i => deficit w X (univ.erase i)) hδ)
    (show 0 ≤ 1/(n:ℝ) by positivity)).trans hp
  have h1 : 1 / (n:ℝ) * (n+1) = 1+1/(n:ℝ) := by field_simp
  rw [← mul_assoc, h1, mul_comm ((n:ℝ)+1), h1, add_sub_cancel_left] at h
  exact h

end EntropySubgroups
