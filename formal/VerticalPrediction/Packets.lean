import VerticalPrediction.Mismatch

/-!
# Polynomial exponential signals

The matrix rank of the difference of two packets uses the same
frequencies and degrees as one packet. No spectral separation is assumed.
-/

namespace VerticalPrediction
noncomputable section

variable {B : Type*} [Fintype B] {d : B → ℕ}

def packet (w : B → ℂ) (c : (b : B) → Fin (d b) → ℂ) (j : ℕ) :=
  ∑ b, w b ^ j * ∑ k : Fin (d b), c b k * (j : ℂ) ^ k.val

lemma packet_sub (w : B → ℂ) (c e : (b : B) → Fin (d b) → ℂ) :
    packet w (c-e) = fun j => packet w c j - packet w e j := by
  funext j
  simp only [packet, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma binomial {d : ℕ} (k : Fin d) (x y : ℂ) :
    (x+y) ^ k.val =
    ∑ i : Fin d, x ^ i.val * y ^ (k.val-i.val) * (k.val.choose i.val : ℂ) := by
  rw [add_pow, Fin.sum_univ_eq_sum_range
    (fun i => x ^ i * y ^ (k.val-i) * (k.val.choose i : ℂ))]
  refine Finset.sum_subset (Finset.range_mono (show k.val + 1 ≤ d by omega)) ?_
  intro i _ hi
  have hk : k.val < i := by simp at hi; omega
  simp [Nat.choose_eq_zero_of_lt hk]

theorem rank_packet (J : ℕ) (w : B → ℂ) (c : (b : B) → Fin (d b) → ℂ) :
    (hankel J (packet w c)).rank ≤ ∑ b, d b := by
  let L : Matrix (Fin J) (Σ b, Fin (d b)) ℂ := Matrix.of fun r i =>
    w i.1 ^ r.val * (r.val : ℂ) ^ i.2.val
  let R : Matrix (Σ b, Fin (d b)) (Fin J) ℂ := Matrix.of fun i s =>
    w i.1 ^ s.val * ∑ k : Fin (d i.1), c i.1 k * (s.val : ℂ) ^ (k.val-i.2.val) *
      (k.val.choose i.2.val : ℂ)
  have he : hankel J (packet w c) = L * R := by
    ext r s
    simp only [hankel_apply, packet, Nat.cast_add, binomial, Matrix.mul_apply,
      Fintype.sum_sigma, L, R, Matrix.of_apply, pow_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans_eq
    (by simp [Fintype.card_sigma]))

theorem predict_packet {z : ℂ} {K t : ℕ} {g u : ℕ → ℂ}
    (w : B → ℂ) (c e : (b : B) → Fin (d b) → ℂ)
    (hz : z ^ (2^K) = 1) (ht : 6 ≤ t)
    (hr : 3200 * (∑ b, d b) ^ 2 ≤ 2^t)
    (hu : ∀ j, ‖u j‖ = 1)
    (hv : 272 * discrepancy (2^K) (fun j => packet w c j - packet w e j) g ≤
      (↑(2^K : ℕ) : ℝ))
    (hg : 272 * discrepancy (2^K) g (fun j => u j * (phase z j - 1)) ≤
      (↑(2^K : ℕ) : ℝ)) : z ^ (2^t) = 1 := by
  rw [← packet_sub] at hv
  exact predict_twisted hz ht
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rank_packet _ w (c-e)) 2)).trans hr)
    hu hv hg

end
end VerticalPrediction
