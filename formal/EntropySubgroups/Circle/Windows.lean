import EntropySubgroups.Circle.Blocks

/-! A separate window for each block, including a possible zero score. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open EntropyIncrements Window Correlated

theorem test_lift {l x m q a b r : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : exp l * q ≤ 1) (h₂ : exp l ≤ q * exp (2*r))
    (hi : q*x^2*(1-m) ≤ m*(b+q^2*a)) :
    lift l (1-m) ≤ (a+(1-x)^2) + exp (2*r)*b := by
  have hu : 1-m ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hm.2, sub_le_self _ hm.1⟩
  rcases hm.1.eq_or_lt with he | hm'
  · rw [← he, sub_zero, mul_one, zero_mul] at hi
    have hx := le_of_mul_le_mul_left (hi.trans_eq (mul_zero q).symm) hq
    have hx0 : x = 0 := by nlinarith only [hx]
    rw [hx0]
    linarith only [(lift_mem l hu).2, ha, mul_nonneg (exp_pos (2*r)).le hb]
  have hw := separate_terms hm' hq ha hb (exp_pos _).le h₁ h₂ hi
  have hd := denom_pos l hu
  have hden : 1 - lift l (1-m) = m / (1 + (exp l - 1) * (1-m)) := by
    rw [lift, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have hl : lift l (1-m) < 1 :=
    sub_pos.mp (hden.symm ▸ div_pos hm' hd)
  have hi' := odds_tangent hl x
  have he : odds (lift l (1-m)) = exp l * odds (1-m) := by
    rw [odds, hden, odds, sub_sub_cancel, lift, div_div_div_cancel_right₀ hd.ne', mul_div_assoc]
  rw [he] at hi'
  linarith only [hw, hi']

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}

def blockProfile (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → ℝ) (s : Finset I) :=
  profile (weight w) (blockSum X s) (weight_pos hw) (weight_sum hs)

theorem blockProfile_unit (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → ℝ) (s : Finset I) (t : ℝ) :
    blockProfile hw hs X s t ∈ Set.Icc (0:ℝ) 1 :=
  profile_unit _ _ _ _ _

theorem window_comparison (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → ℝ) (block : B → Finset I) (lam : B → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    (P : Allocation lam) :
    ∃ g : B → Curve, (∀ j t, g j t ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ j, Window.Covers (P.h j) (blockProfile hw hs X (block j)) (g j)) ∧
      ∀ t, (∑ j, P.θ j * g j t) ≤ blockProfile hw hs X univ t := by
  choose g hg hc he using fun j =>
    enveloped (P.length j) (blockProfile_unit hw hs X (block j))
  refine ⟨g, hg, hc, fun t => ?_⟩
  let Y := blockSum X univ
  let x := J (weight w) Y t
  let a := noiseResidual (weight w) Y t
  let b := fun j => projectedVar w (block j) (signalScore (weight w) Y t)
  have hi (j : B) : P.θ j * g j t ≤ P.θ j * (a+(1-x)^2) + lam j * b j := by
    obtain ⟨u, hu, hu'⟩ := he j t
    have hq : exp (-(2*u)) ∈ Set.Ioc (0:ℝ) 1 :=
      ⟨exp_pos _, exp_le_one_iff.mpr (by linarith only [hu.1])⟩
    have ht := block_bound hw hs X (block j) t _ hq
    rw [log_exp, show t- -(2*u)/2 = t+u by ring] at ht
    obtain ⟨h₁, h₂⟩ := tent_factors (h := P.h j) (u := u)
    have hb : 0 ≤ b j := projectedVar_nonneg hw _ _
    have hz : 0 ≤ a := Correlated.norm2_nonneg _
    have hr : g j t ≤ (a+(1-x)^2) + exp (2 * P.h j)*b j := by
      rw [hu']
      exact test_lift (J_unit _ _ (weight_pos hw) (weight_sum hs) _) hq.1 hz hb h₁ h₂ ht
    linarith only [mul_le_mul_of_nonneg_left hr (P.pos j),
      mul_le_mul_of_nonneg_right (P.cap j) hb]
  have hb : (∑ j, lam j * b j) + a ≤ x * (1-x) :=
    block_budget hw hs X block lam hlam hpack t
  have h := sum_le_sum (s := univ) fun j _ => hi j
  rw [sum_add_distrib, ← sum_mul, P.total] at h
  change _ ≤ 1 - x
  linarith only [h, hb]

end EntropySubgroups.Circle
