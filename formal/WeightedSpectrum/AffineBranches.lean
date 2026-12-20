import WeightedSpectrum.AffineUnitMaps

/-! Cardinality, absence of a common fixed point and distinctness
of the generators. The overlap occurs in length two. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Finset Letter

variable (S : System)

theorem symbol_count : Fintype.card S.Symbol = S.b + S.d := by
  have h := S.alphabet_sum (fun _ => 1)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rw [Fintype.card_coe]
  exact_mod_cast h

theorem no_fixed_point : ¬ ∃ x : ℝ, ∀ e ∈ S.alphabet, S.branch e x = x := by
  rintro ⟨x, hx⟩
  have h₀ : low 0 ∈ S.alphabet := S.mem_alphabet.mpr S.d_pos
  have h₁ : low 1 ∈ S.alphabet := S.mem_alphabet.mpr S.d_two
  have h := (hx _ h₀).trans (hx _ h₁).symm
  have ha := S.a_real
  simp only [branch, letter, Nat.cast_zero, Nat.cast_one, add_zero] at h
  field_simp at h
  linarith only [h]

theorem branch_injective (hs : S.b < S.a^2) {e f : Letter}
    (h : Set.EqOn (S.branch e) (S.branch f) (Set.Icc (0 : ℝ) 1)) : e = f := by
  have hz := h (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  have hu := h (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have he : S.factor e = S.factor f := by
    simp only [branch_formula, mul_zero, mul_one, add_zero] at hz hu
    exact add_left_cancel ((congrArg (fun t => t + S.factor e) hz).symm.trans hu)
  have ha := S.a_real
  have hb := S.b_real
  have hlt : S.lowRatio < S.highRatio := by
    rw [lowRatio, highRatio, div_lt_div_iff₀ ha hb, one_mul, ← sq]
    exact_mod_cast hs
  cases e with
  | high i =>
    cases f with
    | low j => exact (hlt.ne he.symm).elim
    | high j =>
      simp only [branch, letter, mul_zero, zero_add] at hz
      field_simp at hz
      exact congrArg high (by exact_mod_cast hz)
  | low i =>
    cases f with
    | high j => exact (hlt.ne he).elim
    | low j =>
      simp only [branch, letter, mul_zero, zero_add] at hz
      field_simp at hz
      exact congrArg low (by exact_mod_cast hz)

theorem probability_rational (a : ℚ) (e : Letter) :
    ∃ p : ℚ, (p : ℝ) = S.letterMass (a : ℝ) (1-(a : ℝ)) e := by
  cases e with
  | high i => exact ⟨a/S.b, by simp⟩
  | low i => exact ⟨(1-a)/S.d, by simp⟩

theorem positive_rational_mass {α : ℝ} (hα : 0 < α) (hβ : α < 1)
    {a : ℚ} (ha : (a : ℝ) = α) (e : S.Symbol) :
    ∃ p : ℚ, 0 < p ∧ (p : ℝ) = (S.symbolLaw α).real {e} := by
  rw [S.symbolLaw_singleton hα.le hβ.le]
  obtain ⟨p,hp⟩ := S.probability_rational a e.val
  rw [ha] at hp
  refine ⟨p, ?_, hp⟩
  have ht : 0 < (p : ℝ) := by
    rw [hp]
    have hb := S.b_real
    have hd := S.d_real
    have hl := sub_pos.mpr hβ
    cases e.val <;> simp only [letterMass] <;> positivity
  exact_mod_cast ht

end WeightedSpectrum.Affine.System
