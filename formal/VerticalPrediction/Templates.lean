import VerticalPrediction.Packets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-word templates and a unique preceding block

The known suffix supplies an arbitrary baseline and unit twists.
Exponentials of the integer prefix encode exact dyadic phases.
-/

namespace VerticalPrediction
noncomputable section

open Real

def root (K M : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (((3:ℂ)^M * (a:ℂ) / 2^K) * (2 * (π:ℂ) * Complex.I))

lemma root_unit_norm (K M : ℕ) (a : ℤ) : ‖root K M a‖ = 1 := by
  unfold root
  have he : (3:ℂ)^M * (a:ℂ) / 2^K * (2 * (π:ℂ) * Complex.I) =
      ((((3:ℝ)^M * a / 2^K) * (2*π) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.norm_exp_ofReal_mul_I]

lemma root_add (K M : ℕ) (a b : ℤ) :
    root K M (a+b) = root K M a * root K M b := by
  unfold root
  rw [← Complex.exp_add, Int.cast_add]
  congr 1
  ring

lemma root_drop (t l M : ℕ) (a : ℤ) :
    root (t+l) M a ^ (2^t) = root l M a := by
  unfold root
  rw [← Complex.exp_nat_mul, pow_add]
  congr 1
  push_cast
  field_simp

lemma root_full (K M : ℕ) (a : ℤ) : root K M a ^ (2^K) = 1 := by
  refine (root_drop K 0 M a).trans ?_
  simp only [root, pow_zero, div_one]
  convert Complex.exp_int_mul_two_pi_mul_I ((3:ℤ)^M * a) using 3
  push_cast
  rfl

lemma root_recovers (l M : ℕ) (a : ℤ) (h : root l M a = 1) : (2:ℤ)^l ∣ a := by
  have hcop : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  apply (show IsCoprime ((2:ℤ)^l) ((3:ℤ)^M) from hcop.pow).dvd_of_dvd_mul_left
  obtain ⟨b,hb⟩ := Complex.exp_eq_one_iff.mp h
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he := mul_right_cancel₀ (show (2:ℂ)*π*Complex.I ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) hb
  rw [div_eq_iff (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)), mul_comm (b:ℂ)] at he
  exact ⟨b, by exact_mod_cast he⟩

def template (K M : ℕ) (u : ℕ → ℂ) (a : ℤ) (j : ℕ) :=
  u j * phase (root K M a) j

lemma template_sub (K M : ℕ) (u : ℕ → ℂ) (a b : ℤ) (j : ℕ) :
    template K M u a j - template K M u b j =
      template K M u b j * (phase (root K M (a-b)) j - 1) := by
  have he : root K M a = root K M b * root K M (a-b) := by
    rw [← root_add]
    congr 1
    ring
  simp only [template, phase, he, mul_pow]
  ring

def fits {B : Type*} [Fintype B] (K M : ℕ) (d : B → ℕ) (w : B → ℂ)
    (u base : ℕ → ℂ) (a : ℤ) :=
  ∃ c : (b : B) → Fin (d b) → ℂ,
    272 * discrepancy (2^K) (packet w c) (fun j => template K M u a j - base j)
      ≤ (↑(2^K : ℕ) : ℝ)

variable {K t l M : ℕ} {B : Type*} [Fintype B] {d : B → ℕ} {w : B → ℂ} {u base : ℕ → ℂ}

lemma sub_discrepancy (J : ℕ) (a b c e : ℕ → ℂ) :
    discrepancy J (fun j => a j - b j) (fun j => c j - e j) ≤
      2 * discrepancy J a c + 2 * discrepancy J b e := by
  simp only [discrepancy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := scalar_triangle (a j - c j) 0 (b j - e j)
  rw [sub_zero, zero_sub, norm_neg] at h
  rw [show a j - b j - (c j - e j) = a j - c j - (b j - e j) by ring]
  exact h

theorem fits_unique {a b : ℤ} (hK : K = t+l) (ht : 6 ≤ t)
    (hr : 3200 * (∑ b, d b) ^ 2 ≤ 2^t)
    (hu : ∀ j, ‖u j‖ = 1)
    (ha : fits K M d w u base a) (hb : fits K M d w u base b) :
    a % (2^l) = b % (2^l) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨e,he⟩ := hb
  have hn (j : ℕ) : ‖template K M u b j‖ = 1 := by
    rw [template, norm_mul, hu, phase, norm_pow, root_unit_norm, one_pow, mul_one]
  have hd := sub_discrepancy (2^K) (packet w c) (packet w e)
    (fun j => template K M u a j - base j) (fun j => template K M u b j - base j)
  simp only [sub_sub_sub_cancel_right, template_sub, ← packet_sub] at hd
  have hs := predict_modulus (root_full K M (a-b)) ht
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rank_packet _ w (c-e)) 2)).trans hr)
    (close_of_discrepancy hn (by linarith))
  rw [hK, root_drop] at hs
  exact (Int.modEq_iff_dvd.mpr (root_recovers l M (a-b) hs)).symm

end
end VerticalPrediction
