import PhaseScales.ThreeScales

/-!
# An infinite sequence with separated distinguishing orders

The standard primitive additive character is used for the sequence.
The pointwise existence result in ThreeScales is uniform in the choice.
-/

namespace PhaseScales.Seven

open Filter Topology

structure Parameters where
  prime : ℕ
  isPrime : prime.Prime
  allowed : prime % 8 = 1
  theta : ZMod prime
  root : theta ^ 2 = 2

noncomputable def Parameters.complex (s : Parameters) : ℕ := by
  letI : Fact s.prime.Prime := ⟨s.isPrime⟩
  exact complexOrder s.theta ZMod.stdAddChar

noncomputable def Parameters.absolute (s : Parameters) : ℕ := by
  letI : Fact s.prime.Prime := ⟨s.isPrime⟩
  exact absoluteOrder s.theta ZMod.stdAddChar

private theorem one_step (n : ℕ) :
    ∃ s : Parameters, n < s.prime ∧ n < s.complex ∧ (n + 1) * s.complex < s.absolute := by
  obtain ⟨p,hp,hpn,h₈,h⟩ := separated n (n+1) n
  obtain ⟨t,ht⟩ := allowed_root h₈
  exact ⟨⟨p,hp.out,h₈,t,ht⟩,hpn,h t ZMod.stdAddChar ht (ZMod.isPrimitive_stdAddChar p)⟩

/-- Both orders diverge and the complex order is little-o of the absolute
order along this sequence of allowed primes. -/
theorem separated_sequence :
    ∃ s : ℕ → Parameters,
      Tendsto (fun n => (s n).prime) atTop atTop ∧
      Tendsto (fun n => (s n).complex) atTop atTop ∧
      Tendsto (fun n => (s n).absolute) atTop atTop ∧
      Tendsto (fun n => ((s n).complex : ℝ) / (s n).absolute) atTop (𝓝 0) := by
  choose s hs using one_step
  have hab (n : ℕ) : (s n).complex < (s n).absolute :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) (hs n).2.2
  refine ⟨s,tendsto_atTop_mono (fun n => (hs n).1.le) tendsto_id,
    tendsto_atTop_mono (fun n => (hs n).2.1.le) tendsto_id,
    tendsto_atTop_mono (fun n => ((hs n).2.1.trans (hab n)).le) tendsto_id,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro n
    have hn : 0 < ((s n).absolute : ℝ) := by
      exact_mod_cast Nat.zero_lt_of_lt (hab n)
    rw [div_le_div_iff₀ hn (by positivity), one_mul, mul_comm]
    exact_mod_cast (hs n).2.2.le

end PhaseScales.Seven
