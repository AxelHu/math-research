import BooleanMixing.Waves

/-! The removable values of the Fourier integral at the lattice nodes. -/

noncomputable section
namespace BooleanMixing

open Complex

theorem segment_node {z : ℂ} (hz : exp (z*I) = 1) :
    segment z = if z = 0 then 1 else 0 := by
  split
  · next h => rw [h, segment_zero]
  · next h => rw [segment_ne h, prefactor, hz, sub_self, zero_div]

theorem wave_origin (i : ℕ) : waveIntegral i 0 = 1 := by
  have hp : (frequency i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (frequency_pos i).ne'
  have hn : exp (-(frequency i : ℂ) * I) = 1 := by
    rw [neg_mul, exp_neg, node_period, inv_one]
  rw [wave_integral, segment_zero, zero_add, zero_sub, segment_node (node_period i),
    segment_node hn, if_neg hp, if_neg (neg_ne_zero.mpr hp)]
  ring

theorem wave_even_node (i j : ℕ) (z : ℂ) (hz : (frequency j : ℂ)^2 = z^2) :
    waveIntegral i z = if i = j then -(1:ℂ) / 2 else 0 := by
  have hj : (frequency j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (frequency_pos j).ne'
  have hne : (frequency j : ℂ) + frequency i ≠ 0 := by
    rw [← ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos (frequency_pos j) (frequency_pos i)).ne'
  have he : exp (z * I) = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz.symm with h | h
    · rw [h, node_period]
    · rw [h, neg_mul, exp_neg, node_period, inv_one]
  have h0 : z ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hj
    rw [hz, h, zero_pow (by decide : 2 ≠ 0)]
  have h1 : exp ((z + frequency i) * I) = 1 := by
    rw [add_mul, exp_add, he, node_period, one_mul]
  have h2 : exp ((z - frequency i) * I) = 1 := by
    rw [sub_mul, exp_sub, he, node_period, div_one]
  rw [wave_integral, segment_node he, segment_node h1, segment_node h2, if_neg h0]
  by_cases hij : i = j
  · subst j
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz.symm with h | h
    · rw [h, if_neg hne, sub_self, if_pos rfl, if_pos rfl]
      ring
    · have hm : -(frequency i : ℂ) - frequency i ≠ 0 := by
        rw [show -(frequency i : ℂ) - frequency i = -((frequency i : ℂ) + frequency i) by ring]
        exact neg_ne_zero.mpr hne
      rw [h, if_neg hm, neg_add_cancel, if_pos rfl, if_pos rfl]
      ring
  · have ha : (frequency j : ℂ)^2 ≠ (frequency i : ℂ)^2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
      have h : StrictMono (fun n => frequency n ^ 2) :=
        fun m _ e => pow_lt_pow_left₀ (frequency_strict e) (frequency_pos m).le (by decide)
      exact fun e => hij (h.injective (Complex.ofReal_inj.mp e)).symm
    have hb : z + (frequency i : ℂ) ≠ 0 := by
      intro heq
      apply ha
      rw [hz, eq_neg_of_add_eq_zero_left heq, neg_sq]
    have hc : z - (frequency i : ℂ) ≠ 0 := by
      intro heq
      apply ha
      rw [hz, sub_eq_zero.mp heq]
    rw [if_neg hij, if_neg hb, if_neg hc]
    ring

end BooleanMixing
