import BooleanMixing.Representation

/-! Interlacing and simplicity in the original frequency variable. -/

noncomputable section
namespace BooleanMixing.Representation

open Set

variable (L : Representation)

theorem real_gap {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (frequency n) (frequency (n+1))) :
    x^2 ∈ L.spectrum.gap n := by
  constructor
  · rw [L.pole]
    exact pow_lt_pow_left₀ hx.1 (frequency_pos n).le (by decide)
  · rw [L.pole]
    exact pow_lt_pow_left₀ hx.2 ((frequency_pos n).trans hx.1).le (by decide)

theorem square_root {n : ℕ} {u : ℝ} (hu : u ∈ L.spectrum.gap n) :
    Real.sqrt u ∈ Ioo (frequency n) (frequency (n+1)) ∧ Real.sqrt u ^ 2 = u := by
  have hp := (L.spectrum.pos n).trans hu.1
  have hsq := Real.sq_sqrt hp.le
  have hl := hu.1
  have hr := hu.2
  rw [L.pole] at hl hr
  exact ⟨⟨by nlinarith [frequency_pos n, Real.sqrt_nonneg u],
    by nlinarith [frequency_pos (n+1), Real.sqrt_nonneg u]⟩, hsq⟩

theorem in_each_gap (n : ℕ) :
    ∃! x : ℝ, x ∈ Ioo (frequency n) (frequency (n+1)) ∧ L.transform x = 0 := by
  obtain ⟨u, ⟨hu, he⟩, huniq⟩ := L.spectrum.root n
  obtain ⟨hg, hs⟩ := L.square_root hu
  refine ⟨Real.sqrt u, ⟨hg, L.to_zero hu he ?_⟩, ?_⟩
  · rw [← Complex.ofReal_pow, hs]
  · intro y hy
    have hy2 := L.real_gap hy.1
    have hval := (L.regular_iff (L.regular_of_zero hy.2)).mp hy.2
    rw [← Complex.ofReal_pow, L.spectrum.real_axis, Complex.ofReal_eq_zero] at hval
    have hsy := huniq _ ⟨hy2, hval⟩
    nlinarith only [hs, hsy, (frequency_pos n).trans hy.1.1, Real.sqrt_nonneg u]

theorem no_other_zero {z : ℂ} (hz : L.transform z = 0) :
    ∃ n x, x ∈ Ioo (frequency n) (frequency (n+1)) ∧
      L.transform x = 0 ∧ (z = (x : ℂ) ∨ z = -(x : ℂ)) := by
  obtain ⟨n, u, hu, he, hs⟩ := L.from_zero hz
  obtain ⟨hg, hr⟩ := L.square_root hu
  have ha : (Real.sqrt u : ℂ)^2 = (u : ℂ) := by rw [← Complex.ofReal_pow, hr]
  exact ⟨n, _, hg, L.to_zero hu hs ha, sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans ha.symm)⟩

theorem both_signs {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (frequency n) (frequency (n+1)))
    (he : L.transform x = 0) : L.transform (-(x : ℂ)) = 0 := by
  have hv := (L.regular_iff (L.regular_of_zero he)).mp he
  rw [← Complex.ofReal_pow, L.spectrum.real_axis, Complex.ofReal_eq_zero] at hv
  apply L.to_zero (L.real_gap hx) hv
  rw [neg_sq, Complex.ofReal_pow]

theorem zero_set :
    ∃ ξ : ℕ → ℝ, (∀ n, frequency n < ξ n ∧ ξ n < frequency (n+1)) ∧
      (∀ z : ℂ, L.transform z = 0 ↔ ∃ n, z = (ξ n : ℂ) ∨ z = -(ξ n : ℂ)) ∧
      ∀ z : ℂ, L.transform z = 0 → deriv L.transform z ≠ 0 := by
  choose ξ hξ hu using fun n => show ∃ x : ℝ,
      (x ∈ Ioo (frequency n) (frequency (n+1)) ∧ L.transform x = 0) ∧
      ∀ y : ℝ, (y ∈ Ioo (frequency n) (frequency (n+1)) ∧ L.transform y = 0) → y = x
    from L.in_each_gap n
  refine ⟨ξ, fun n => (hξ n).1, ?_, fun _ => L.simple⟩
  intro z
  constructor
  · intro hz
    obtain ⟨n, x, hx, he, h⟩ := L.no_other_zero hz
    rw [hu n x ⟨hx, he⟩] at h
    exact ⟨n, h⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact (hξ n).2
    · exact L.both_signs (hξ n).1 (hξ n).2

end BooleanMixing.Representation
