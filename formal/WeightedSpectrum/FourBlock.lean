import WeightedSpectrum.FourBinary
import WeightedSpectrum.FourFibre

/-! Every retained numerator occurs as the translation digit of a
word with just one exceptional letter. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset Letter

namespace System
variable (S : System)

theorem inserted_act {r q m i u v : ℕ} {e : Letter} (hq : 0 < q)
    (he : ∀ x, S.letter e x = r*x/q) (hi : i ≤ m)
    (hu : u < 2^i) (hv : v < 2^(m-i)) (x : ℝ) :
    S.act (binary i u ++ e :: binary (m-i) v) x =
      ((r : ℝ)*x + digit r q m i (u,v)) / (↑(q*2^m : ℕ) : ℝ) := by
  rw [act_append, S.binary_act hu, act_cons, he, S.binary_act hv]
  have hp : (2 : ℝ)^m = 2^i * 2^(m-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  simp only [digit, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hp]
  field_simp
  ring

theorem output_of_formula {w : Word} {r D z : ℕ}
    (h : ∀ x, S.act w x = ((r : ℝ)*x+z)/D) :
    S.output w = ((r : ℝ)/D, (z : ℝ)/D) := by
  have h0 : S.act w 0 = (z : ℝ)/D := by simpa using h 0
  have h1 := h 1
  rw [S.act_affine w, h0] at h1
  refine Prod.ext ?_ h0
  change weight S.factor w = (r : ℝ)/D
  rw [mul_one, mul_one, add_div] at h1
  linarith only [h1]

theorem block_realization {r q m z : ℕ} {e : Letter}
    (hq : 0 < q) (he : ∀ x, S.letter e x = r*x/q)
    {p : Law} {b : ℝ} (hp : ∀ j, p.prob (bit j) = b)
    (hz : z ∈ choices r q m) :
    ∃ w : Word, w.length = m+1 ∧
      S.output w = ((r : ℝ)/↑(q*2^m : ℕ), (z : ℝ)/↑(q*2^m : ℕ)) ∧
      weight p.prob w = b^m * p.prob e := by
  obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
  obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp hz
  have hi : j+1 ≤ m := mem_range.mp hj
  have hu := (safe_lt (Nat.succ_pos j) (mem_product.mp huv).1).1
  have hv := mem_range.mp (mem_product.mp huv).2
  refine ⟨binary (j+1) u ++ e :: binary (m-(j+1)) v, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, binary_length]
    omega
  · exact S.output_of_formula (S.inserted_act hq he hi hu hv)
  · rw [weight_append, weight_cons, binary_weight hp, binary_weight hp,
      mul_comm (p.prob e) (b ^ _), ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

end System
end WeightedSpectrum.Four
