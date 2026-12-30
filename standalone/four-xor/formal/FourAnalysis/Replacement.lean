module

public import FourAnalysis.Cauchy

@[expose] public section

/-!
# Replacing the first two tests by genuine quadratic phases

The inverse theorem is applied to the conditional average of the other
factors. Correlation of the original test with a phase alone would not
justify a replacement inside the four-linear form.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W] [Fintype X] [Fintype W]
  {A B R S : X →+ W} {C : ℕ}

/-- Uniform four-station correlation in absolute value. -/
def bias (A B R S : X →+ W) (q : X → ℂ) (a b r s : W → ℂ) : ℝ :=
  ‖𝔼 x, a (A x) * (q x * (b (B x) * (r (R x) * s (S x))))‖

omit [Fintype W] in
lemma bias_nonneg (A B R S : X →+ W) (q : X → ℂ) (a b r s : W → ℂ) :
    0 ≤ bias A B R S q a b r s := norm_nonneg _

/-- Partial average of all factors other than the test on A. -/
def conditional (h : Coordinates A B) (v : X → ℂ) (x : W) : ℂ :=
  𝔼 y, v (h.pair.symm (x, y))

lemma conditional_eq (h : Coordinates A B) (a : W → ℂ) (v : X → ℂ) :
    (𝔼 z, a (A z) * v z) = 𝔼 x, a x * conditional h v x := by
  rw [h.expand]
  simp only [h.fst, conditional, mul_expect]

omit [Fintype X] in
lemma conditional_bounded (h : Coordinates A B) {v : X → ℂ} (hv : Bounded v) :
    Bounded (conditional h v) :=
  fun x => (hv.comp (fun y => h.pair.symm (x, y))).mean

lemma conditional_gain (h : Coordinates A B) {a : W → ℂ} (ha : Bounded a) (v : X → ℂ) :
    ‖𝔼 z, a (A z) * v z‖ ^ 2 ≤ ‖𝔼 z, conj (conditional h v (A z)) * v z‖ := by
  rw [conditional_eq h, conditional_eq h (fun x => conj (conditional h v x))]
  refine (mul_mean_sq ha (conditional h v)).trans ?_
  have he (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  apply le_trans _ (Complex.re_le_norm _)
  rw [mean_re]
  exact expect_le_expect (fun _ _ => (he _).symm.le)

lemma u3_conj (f : W → ℂ) : U3Power (fun x => conj (f x)) = U3Power f := by
  simp only [U3Power, diff_conj, ← mean_conj, Complex.conj_re]

/-- One station can be replaced while losing only a fixed power. -/
theorem replace_first (inv : Inverse W C)
    (hB : Coordinates A B) (hR : Coordinates A R) (hS : Coordinates A S)
    {q : X → ℂ} (hq : Quadratic q) {a b r s : W → ℂ}
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    ∃ p : W → ℂ, Quadratic p ∧
      bias A B R S q a b r s ^ (2 * C) ≤ bias A B R S q p b r s := by
  let v : X → ℂ := fun x => q x * (b (B x) * (r (R x) * s (S x)))
  let f := conditional hB v
  have hv : Bounded v := hq.bounded.mul ((hb.comp B).mul ((hr.comp R).mul (hs.comp S)))
  have hf : Bounded f := conditional_bounded hB hv
  let δ := bias A B R S q a b r s ^ 2
  have hδ : 0 ≤ δ := sq_nonneg _
  have hδ₁ : δ ≤ 1 := pow_le_one₀ (norm_nonneg _) (((ha.comp A).mul hv).mean)
  have hu : δ ^ 8 ≤ U3Power f := by
    rw [← u3_conj]
    refine (pow_le_pow_left₀ hδ (conditional_gain hB ha v) 8).trans ?_
    exact controlled hB hR hS hq hb hr hs (fun x => conj (f x))
  obtain ⟨p, hp, hcorr⟩ := inv f hf δ hδ hδ₁ hu
  refine ⟨fun x => conj (p x), hp.conj, ?_⟩
  rw [pow_mul]
  refine hcorr.trans_eq ?_
  unfold bias
  rw [conditional_eq hB (fun x => conj (p x))]
  congr 1
  exact expect_congr rfl (fun x _ => mul_comm _ _)

/-- The final two tests are deliberately left unrestricted within the unit disk. -/
theorem replace_two (inv : Inverse W C)
    (hAB : Coordinates A B) (hAR : Coordinates A R) (hAS : Coordinates A S)
    (hBR : Coordinates B R) (hBS : Coordinates B S)
    {q : X → ℂ} (hq : Quadratic q) {a b r s : W → ℂ}
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    ∃ p t : W → ℂ, Quadratic p ∧ Quadratic t ∧
      bias A B R S q a b r s ^ ((2 * C) ^ 2) ≤ bias A B R S q p t r s := by
  obtain ⟨p, hp, hp'⟩ := replace_first inv hAB hAR hAS hq ha hb hr hs
  obtain ⟨t, ht, ht'⟩ := replace_first inv hAB.symm hBR hBS
    (hq.mul (hp.comp A)) hb (show Bounded (fun _ => (1 : ℂ)) by intro x; simp) hr hs
  refine ⟨p, t, hp, ht, ?_⟩
  have he (w : W → ℂ) :
      bias B A R S (fun x => q x * (p ∘ A) x) w (fun _ => 1) r s =
      bias A B R S q p w r s := by
    unfold bias
    congr 1
    refine expect_congr rfl (fun x _ => ?_)
    simp only [Function.comp_apply]
    ring
  rw [he, he] at ht'
  rw [sq, pow_mul]
  exact (pow_le_pow_left₀ (by unfold bias; positivity) hp' (2 * C)).trans ht'

end
end FourAnalysis
