import ECDigits

/-! # Two-coefficient separation and a strict entropy margin -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace ContactLaw


variable {I : Type*} [LinearOrder I] {n : ℕ}

/-- The coefficient disk gives a strictly positive gap even when
the two stream coefficients have different absolute values. -/
lemma gap {r a b : ℝ} (hr : 0 ≤ r) (hs : r < 1/4)
    (ha : 1-r/(1-r) ≤ a) (hb : 1-r/(1-r) ≤ b)
    (ha' : a ≤ 1+r/(1-r)) (hb' : b ≤ 1+r/(1-r)) :
    (a+b)*r/(1-r) < min a b := by
  have hp : 0 < 1-r := by linarith
  have hq : 0 < 1-2*r := by linarith
  have orderedRatio (x y : ℝ) (h : 1-r/(1-r) ≤ x) (k : y ≤ 1+r/(1-r)) :
      (x+y)*r/(1-r) < x := by
    have hk : y*(1-2*r) ≤ x := by
      calc
        _ ≤ (1+r/(1-r))*(1-2*r) := mul_le_mul_of_nonneg_right k hq.le
        _ = 1-r/(1-r) := by field_simp; ring
        _ ≤ _ := h
    have h0 : 0 < x := lt_of_lt_of_le (sub_pos.mpr ((div_lt_one hp).mpr (by linarith))) h
    have h1 : y ≤ x/(1-2*r) := (le_div_iff₀ hq).mpr hk
    calc
      _ ≤ (x+x/(1-2*r))*r/(1-r) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right h1 _) hr) hp.le
      _ = x * (2*r/(1-2*r)) := by field_simp; ring
      _ < x := mul_lt_of_lt_one_right h0 ((div_lt_one hq).mpr (by linarith))
  refine lt_min (orderedRatio a b ha hb') ?_
  rw [add_comm a b]
  exact orderedRatio b a hb ha'

/-- For a fixed continuation of the last bounded segment the candidates
here consist of the earlier words. If they have the same masks and the
same past, a different unordered pair needs at least the smaller modulus
in one coordinate. Its available budget consists of later digits and
the error from the common truncation of the two masks. -/
structure GapData (i : I) (S : Finset (Words I n)) where
  r : ℝ
  radius : 0 ≤ r
  small : r < 1/4
  cost : ∀ x ∈ S, ∀ y ∈ S, mask i x = mask i y → ∀ k : Fin n,
    (∀ l < k, x.1 l = y.1 l ∧ x.2 l = y.2 l) →
    ∀ j, count (x.1 k) (x.2 k) j ≠ count (y.1 k) (y.2 k) j →
    ∃ a b slack : ℝ, 1-r/(1-r) ≤ a ∧ 1-r/(1-r) ≤ b ∧
      a ≤ 1+r/(1-r) ∧ b ≤ 1+r/(1-r) ∧
      slack ≤ (min a b-(a+b)*r/(1-r))/2 ∧ min a b ≤ (a+b)*r/(1-r)+slack

theorem GapData.decodes {i : I} {S : Finset (Words I n)} (d : GapData i S) :
    Decodes i S := by
  intro x hx y hy hm k hk j
  by_contra h
  obtain ⟨a,b,s,ha,hb,ha',hb',hs,ht⟩ := d.cost x hx y hy hm k hk j h
  linarith only [gap d.radius d.small ha hb ha' hb',hs,ht]

theorem GapData.probability {i : I} {S : Finset (Words I n)}
    (d : GapData i S) (p : (Fin n → I) → ℝ) (hp : ∀ w, 0 ≤ p w)
    {M a : ℝ} (hw : ∀ w ∈ S, p w.1 ≤ M*a^n ∧ p w.2 ≤ M*a^n) :
    ∑ w ∈ S, p w.1 * p w.2 ≤ M^2 * (5*a^2)^n := by
  apply (weighted d.decodes p hp hw).trans
  rw [mul_pow,(mul_pow 5 _ n),← pow_mul,← pow_mul a 2 n,mul_comm n 2]
  exact le_of_eq (by ring)

lemma decay_margin {D : ℝ} (hd : 0 < D) (hr : D < 1/5) :
    ∃ a : ℝ, D < a ∧ 5*a^2 < D := by
  let b := 1/5-D
  have hb : 0 < b := sub_pos.mpr hr
  refine ⟨D*(1+b),?_,?_⟩
  · linarith only [mul_pos hd hb]
  have h1 : 5*D*(1+b)^2 < 1 := by
    have he : 5*D*(1+b)^2 = 1-3*b-9*b^2-5*b^3 := by unfold b; ring
    linarith only [he,hb,sq_nonneg b,pow_pos hb 3]
  linarith only [mul_lt_mul_of_pos_left h1 hd]

end ContactLaw
end
