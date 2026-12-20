import VerticalPrediction.Dyadic
import VerticalPrediction.Trace

/-!
# An exact Hankel test on a dyadic shell

Rows have zero correlation unless their indices agree modulo q/32.
Each row also has zero first and second phase moments.
-/

namespace VerticalPrediction

open Matrix ComplexConjugate
noncomputable section

def hankel (J : ℕ) (v : ℕ → ℂ) : Matrix (Fin J) (Fin J) ℂ :=
  Matrix.of fun r s => v (r.val + s.val)

@[simp] lemma hankel_apply {J : ℕ} (v : ℕ → ℂ) (r s : Fin J) :
    hankel J v r s = v (r.val + s.val) := rfl

lemma residue_count {p J : ℕ} (hp : 0 < p) (hd : p ∣ J) (x : ℕ) :
    (∑ u : Fin J, if x % p = u.val % p then (1 : ℝ) else 0) = (J : ℝ) / p := by
  rw [Fin.sum_univ_eq_sum_range (fun u => if x % p = u % p then (1 : ℝ) else 0)]
  obtain ⟨m,rfl⟩ := hd
  have hh : 0 < (p:ℝ) := by exact_mod_cast hp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have ha : (∑ u ∈ Finset.range p,
        if x % p = (p*m + u) % p then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem (x % p) (Finset.mem_range.mpr (Nat.mod_lt _ hp))]
      · simp
      · intro u hu hne
        have hl := Finset.mem_range.mp hu
        simp [Nat.mod_eq_of_lt hl, Ne.symm hne]
    rw [ha, Nat.cast_add, add_div, div_self hh.ne']

variable {z : ℂ} {k J : ℕ}

lemma root_unit {m : ℕ} (hz : z ^ (2 ^ m) = -1) : ‖z‖ = 1 := by
  have h : ‖z‖ ^ (2 ^ m) = 1 ^ (2 ^ m) := by rw [← norm_pow, hz]; simp
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by positivity : (2:ℕ)^m ≠ 0)).mp h

lemma phase_unit {m : ℕ} (hz : z ^ (2 ^ m) = -1) (j : ℕ) : ‖phase z j‖ = 1 :=
  root_unit (phase_root hz j)

lemma shell_gram_off (hz : z ^ (2 ^ (k+6)) = -1) (hJ : 2 ^ (k+7) ∣ J)
    (r u : Fin J) (hne : r.val % (2 ^ (k+2)) ≠ u.val % (2 ^ (k+2))) :
    (hankel J (phase z) * (hankel J (phase z))ᴴ) r u = 0 := by
  let y := phase z r.val * conj (phase z u.val)
  have hy : y ^ (2 ^ (k+6)) = 1 := by
    rw [show y = _ from rfl, mul_pow, ← map_pow, phase_root hz, phase_root hz]
    norm_num
  have h8 : y ^ 8 ≠ 1 := by
    intro he
    have hh : (z ^ 8) ^ (2 ^ (k+3)) = -1 := by
      rw [← pow_mul, show 8 * 2 ^ (k+3) = 2 ^ (k+6) by ring, hz]
    apply hne
    apply phase_collision hh
    rw [phase_pow, phase_pow]
    have hunit : conj (phase z u.val) * phase z u.val = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_unit hz]
      norm_num
    calc
      _ = (y * phase z u.val) ^ 8 := by
        dsimp [y]
        rw [mul_assoc, hunit, mul_one]
      _ = _ := by rw [mul_pow, he, one_mul]
  have hd : 2 ^ (k+6) ∣ J := dvd_trans (pow_dvd_pow 2 (by omega)) hJ
  calc
    _ = ∑ s : Fin J, phase y s.val := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, hankel_apply, hankel_apply,
        phase_add, phase_add]
      dsimp [phase, y]
      rw [mul_pow, map_pow]
    _ = 0 := by
      rw [Fin.sum_univ_eq_sum_range (phase y), dyadic_sum_or_small hy hd h8]

lemma shell_gram_row (hz : z ^ (2 ^ (k+6)) = -1) (hJ : 2 ^ (k+7) ∣ J)
    (r : Fin J) :
    (∑ u, ‖(hankel J (phase z) * (hankel J (phase z))ᴴ) r u‖) ≤
      (J : ℝ) * (J / (2 ^ (k+2) : ℝ)) := by
  have hd : 2 ^ (k+2) ∣ J := dvd_trans (pow_dvd_pow 2 (by omega)) hJ
  have h := residue_count (by positivity) hd r.val
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  split
  · rw [mul_one, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    simp [phase_unit hz]
  · rename_i hn
    rw [shell_gram_off hz hJ r u hn, norm_zero, mul_zero]

lemma shell_moment (hz : z ^ (2 ^ (k+6)) = -1) (hJ : 2 ^ (k+7) ∣ J)
    (r : Fin J) :
    (∑ s : Fin J, phase z (r.val + s.val)) = 0 ∧
    (∑ s : Fin J, phase z (r.val + s.val) ^ 2) = 0 := by
  have hr := phase_root hz r.val
  have hr' : (phase z r.val ^ 2) ^ (2 ^ (k+5)) = -1 := by
    rw [← pow_mul, show 2 * 2 ^ (k+5) = 2 ^ (k+6) by ring, hr]
  rw [← phase_pow] at hr'
  constructor
  · simp only [phase_add, Fin.sum_univ_eq_sum_range]
    exact dyadic_sum (k := k+3) hr (dvd_trans (pow_dvd_pow 2 (by omega)) hJ)
  · simp only [phase_add, ← phase_pow, Fin.sum_univ_eq_sum_range]
    exact dyadic_sum (k := k+2) hr' (dvd_trans (pow_dvd_pow 2 (by omega)) hJ)

lemma shell_correlation (hz : z ^ (2 ^ (k+6)) = -1) (hJ : 2 ^ (k+7) ∣ J) :
    correlation (hankel J (phase z)) (hankel J (fun j => phase z j - 1)) =
      -((J : ℂ)^2) := by
  have ht (j : ℕ) : phase z j * ((‖phase z j - 1‖ ^ 2 : ℝ) : ℂ) =
      2 * phase z j - phase z j ^ 2 - 1 := by
    have hh : phase z j * conj (phase z j) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_unit hz]
      norm_num
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]
    linear_combination (phase z j - 1) * hh
  calc
    _ = ∑ _r : Fin J, -(J : ℂ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      obtain ⟨h₁,h₂⟩ := shell_moment hz hJ r
      simp only [hankel_apply, ht, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, h₂]
      simp
    _ = _ := by simp [sq]

end
end VerticalPrediction
