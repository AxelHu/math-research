import PhaseScales.SevenOrders

/-!
# Grouped powers and the parity of the distinguishing order

At primes congruent to one modulo four all the relevant moments are real.
Odd powers therefore preserve equality, and positive even powers reduce
comparison exactly to equality of absolute values.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.Glue
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]

theorem real_moment (hp : p % 4 = 1) (Q : QuadraticForm (ZMod p) (Cubic p))
    (π τ : Fin 7 → Equiv.Perm I) (ψ : AddChar (ZMod p) ℂ) :
    ∃ u : ℝ, moment (readout p) Q π τ ψ 1 = u := by
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    decide
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hn : t ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide)] at ht
    exact neg_ne_zero.mpr one_ne_zero ht
  have h : conj (moment (readout p) Q π τ ψ 1) = moment (readout p) Q π τ ψ 1 := by
    conv_rhs => rw [← moment_square_scale _ _ _ _ _ 1 hn, ← ht]
    simp [moment, ← AddChar.map_neg_eq_conj]
  exact Complex.conj_eq_iff_real.mp h

variable {d : ℕ} {t : ZMod p} {ψ : AddChar (ZMod p) ℂ}

theorem odd_power_iff (hp : p % 4 = 1) (hd : Odd d)
    (π τ : Fin 7 → Equiv.Perm I) :
    moment (readout p) (twist t) π τ ψ 1 ^ d =
      moment (readout p) (twist (-t)) π τ ψ 1 ^ d ↔
    moment (readout p) (twist t) π τ ψ 1 =
      moment (readout p) (twist (-t)) π τ ψ 1 := by
  obtain ⟨u,hu⟩ := real_moment hp (twist t) π τ ψ
  obtain ⟨v,hv⟩ := real_moment hp (twist (-t)) π τ ψ
  rw [hu,hv,← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_inj,Complex.ofReal_inj]
  exact hd.pow_injective.eq_iff

theorem even_power_iff (hp : p % 4 = 1) (hd : Even d) (hn : d ≠ 0)
    (π τ : Fin 7 → Equiv.Perm I) :
    moment (readout p) (twist t) π τ ψ 1 ^ d =
      moment (readout p) (twist (-t)) π τ ψ 1 ^ d ↔
    ‖moment (readout p) (twist t) π τ ψ 1‖ =
      ‖moment (readout p) (twist (-t)) π τ ψ 1‖ := by
  refine ⟨norm_eq_of_pow_eq hn,fun h => ?_⟩
  obtain ⟨u,hu⟩ := real_moment hp (twist t) π τ ψ
  obtain ⟨v,hv⟩ := real_moment hp (twist (-t)) π τ ψ
  rw [hu,hv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rw [hu,hv,← Complex.ofReal_pow,← Complex.ofReal_pow,← hd.pow_abs u,h,hd.pow_abs]

noncomputable def powerOrder (t : ZMod p) (ψ : AddChar (ZMod p) ℂ) (d : ℕ) : ℕ :=
  sInf {k | distinguishes t ψ (· ^ d) k}

theorem odd_power_order (hp : p % 4 = 1) (hd : Odd d) :
    powerOrder t ψ d = complexOrder t ψ := by
  unfold powerOrder complexOrder
  simp only [distinguishes, ne_eq, odd_power_iff hp hd, id_eq]

theorem even_power_order (hp : p % 4 = 1) (hd : Even d) (hn : d ≠ 0) :
    powerOrder t ψ d = absoluteOrder t ψ := by
  unfold powerOrder absoluteOrder
  simp only [distinguishes, ne_eq, even_power_iff hp hd hn]

end PhaseScales.Seven
