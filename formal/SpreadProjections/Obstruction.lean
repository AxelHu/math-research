import SpreadProjections.Readout

/-! A path may choose the witnessing angle and depth after all observations. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections

namespace ReverseTree

variable {Ω H K : Type*} {J b : ℕ} (R : ReverseTree Ω H K J b)
  [Fintype Ω] [Fintype H] [Fintype K] (ν μ : Law Ω)

/-- The geometric input. At one of the inspected depths there is a union
of children carrying at least a quarter of the reference conditional law.
Every path there, with the same intermediate information, is unstable.
Only positive tilted paths need a witness. -/
def Obstruction (useful marked bad : ℕ → Ω → Prop) : Prop :=
  ∀ i < J, ∀ x, 0 < ν.w x → useful i x → ¬marked i x → ¬bad i x →
    ∃ d : Fin (b+1), ∃ A : H → Prop,
      1/4 ≤ (μ.fibre (R.cut i d) (R.cut i d x)).mass (fun y => A (R.level i y)) ∧
      ∀ y, R.cut i d y = R.cut i d x → A (R.level i y) → bad i y

/-- Cost charged on every path before the depth is selected. -/
def bill (bad : ℕ → Ω → Prop) (i : ℕ) (d : Fin (b+1)) (x : Ω) :=
  128 * R.readCost ν μ i d x +
    16 * ν.conditional (R.cut i d) (fun y => mark (bad i y)) x

omit [Fintype K] in
theorem bill_nonneg (hac : ν.Dominated μ) (bad : ℕ → Ω → Prop) (i : ℕ)
    (d : Fin (b+1)) {x} (hx : 0 < ν.w x) : 0 ≤ R.bill ν μ bad i d x := by
  have hc : 0 ≤ R.readCost ν μ i d x := ν.localCost_nonneg μ hac _ _ hx
  rw [bill, Law.conditional, Law.ev_indicator]
  exact add_nonneg (mul_nonneg (by norm_num) hc)
    (mul_nonneg (by norm_num) (Law.mass_nonneg _ _))

omit [Fintype K] in
theorem witness_bill (hac : ν.Dominated μ) (bad : ℕ → Ω → Prop) (i : ℕ)
    (d : Fin (b+1)) {x} (hx : 0 < ν.w x) (A : H → Prop)
    (hm : 1/4 ≤ (μ.fibre (R.cut i d) (R.cut i d x)).mass (fun y => A (R.level i y)))
    (hf : ∀ y, R.cut i d y = R.cut i d x → A (R.level i y) → bad i y) :
    1 ≤ R.bill ν μ bad i d x := by
  have hc : 0 ≤ R.readCost ν μ i d x := ν.localCost_nonneg μ hac _ _ hx
  have hp := (ν.fibre (R.cut i d) (R.cut i d x)).mass_nonneg (bad i)
  rw [bill, Law.conditional, Law.ev_indicator]
  by_cases h : R.readCost ν μ i d x ≤ 1/128
  · have hq := ν.child_test μ hac (R.cut i d) (R.level i) hx A hm h
    have hsub : (ν.fibre (R.cut i d) (R.cut i d x)).mass (fun y => A (R.level i y)) ≤
        (ν.fibre (R.cut i d) (R.cut i d x)).mass (bad i) := by
      rw [← Law.ev_indicator, ← Law.ev_indicator]
      apply Law.ev_mono
      intro y hy
      by_cases ha : A (R.level i y)
      · simp [mark, ha, hf y (ν.in_fibre (R.cut i d) hx hy).1 ha]
      · simpa [mark,ha] using mark_nonneg (bad i y)
    linarith
  · linarith

omit [Fintype K] in
theorem charge_path (hac : ν.Dominated μ) {useful marked bad : ℕ → Ω → Prop}
    (ho : R.Obstruction ν μ useful marked bad) {i} (hi : i < J)
    {x} (hx : 0 < ν.w x) :
    mark (useful i x) ≤ mark (marked i x) + mark (bad i x) +
      ∑ d, R.bill ν μ bad i d x := by
  have hn (d) (_ : d ∈ univ) := R.bill_nonneg ν μ hac bad i d hx
  have hp := sum_nonneg hn
  have ha := mark_nonneg (marked i x)
  have hb := mark_nonneg (bad i x)
  by_cases hu : useful i x
  · rw [show mark (useful i x) = 1 by simp [mark,hu]]
    by_cases hm : marked i x
    · rw [show mark (marked i x) = 1 by simp [mark,hm]]
      linarith
    by_cases hbad : bad i x
    · rw [show mark (bad i x) = 1 by simp [mark,hbad]]
      linarith
    obtain ⟨d,A,hs,hf⟩ := ho i hi x hx hu hm hbad
    have h := (R.witness_bill ν μ hac bad i d hx A hs hf).trans
      (single_le_sum hn (mem_univ d))
    linarith
  · rw [show mark (useful i x) = 0 by simp [mark,hu]]
    linarith

end ReverseTree

end SpreadProjections
