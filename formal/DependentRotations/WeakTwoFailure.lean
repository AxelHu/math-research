import DependentRotations.WeakTwoMinimum

/-!
# A failed uniform image inclusion produces a positive residual
-/

noncomputable section
namespace DependentRotations.Mixing.Two

variable {K : Type*} [Group K] {H : Subgroup K} {d : K → K → ℝ}

/-- The first two entries can be fixed for the entire target ball. -/
def Covers (H : Subgroup K) (d : K → K → ℝ) (C s : ℝ) : Prop :=
  ∃ a b : H, d a.val 1 + d b.val 1 ≤ C*s ∧ ∀ x : H, d x.val 1 ≤ s^2 →
    ∃ u v : H, d u.val 1 + d v.val 1 ≤ C*s ∧ d (moves a b u v).val x.val = 0

theorem price_bounds {l s C r y : ℝ} (hl : 0 < l) (hs : 0 < s)
    (hb : s ≤ l^2) (hc : l⁻¹ ≤ C) (hr : 0 ≤ r) (hy : 0 ≤ y) (he : r + l*s*y ≤ s^2) :
    r ≤ s^2 ∧ y ≤ l ∧ y ≤ C*s := by
  have hi : y ≤ l⁻¹*s := by
    rw [← div_eq_inv_mul,le_div_iff₀ hl]
    apply le_of_mul_le_mul_right _ hs
    nlinarith
  refine ⟨?_,hi.trans ?_,hi.trans (mul_le_mul_of_nonneg_right hc hs.le)⟩
  · exact (le_add_of_nonneg_right (by positivity : 0 ≤ l*s*y)).trans he
  · rw [← div_eq_inv_mul,div_le_iff₀ hl,← pow_two]
    exact hb

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace H]

theorem failure (hd : BracketDistance d) (hc : ∀ y, Continuous fun x => d x y)
    {C l s : ℝ} (hl : 0 < l) (hs : 0 < s) (hb : s ≤ l^2) (hC : l⁻¹ ≤ C)
    (h : ¬ Covers H d C s) {a b : H} (hab : d a.val 1 + d b.val 1 ≤ C*s) :
    ∃ x u v : H, 0 < d (moves a b u v).val x.val ∧ d (moves a b u v).val x.val ≤ s^2 ∧
      d u.val 1 + d v.val 1 ≤ l ∧ Barrier H d a.val b.val u.val v.val x.val (l*s) := by
  by_contra! hn
  apply h
  refine ⟨a,b,hab,?_⟩
  intro x hx
  obtain ⟨u,v,he,hm⟩ := minimize hd hc a b x (mul_pos hl hs).le
  have hr := hd.nonneg (moves a b u v).val x.val
  obtain ⟨h₁,h₂,h₃⟩ := price_bounds hl hs hb hC hr (add_nonneg (hd.nonneg _ _) (hd.nonneg _ _))
    (he.trans hx)
  refine ⟨u,v,h₃,hr.eq_or_lt.elim Eq.symm ?_⟩
  intro hp
  exact (hn x u v hp h₁ h₂ hm).elim

end DependentRotations.Mixing.Two
