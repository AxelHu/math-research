import EntropySubgroups.Window.Tail

/-!
# Two boundary strips in a short window

Write `h = 2d`. The midpoint shift pays for the integral of `f * (1-f)`
in the interior. The right tail pays for the target gain, leaving a
boundary integral of width `d` on each side.
-/

open EntropyIncrements Filter Real
open scoped Topology
noncomputable section

namespace EntropySubgroups.Window

/-- The part of the profile which can be increased by the midpoint shift. -/
def mobility (f : Curve) : Curve := f * (1 - f)

@[simp] theorem mobility_apply (f : Curve) (x : ℝ) :
    mobility f x = f x * (1 - f x) := rfl

/-- The proposed shortfall plus the remaining interior term. -/
def remaining (δ : ℝ) (f : Curve) (a b : ℝ) := δ + area a b (mobility f) / 2

/-- Two strips of width `d` at the ends of `[a,b]`. -/
def edges (f : Curve) (d a b : ℝ) := area a (a + d) f + area (b - d) b f

variable {a b d δ L R x : ℝ} {f g : Curve}

theorem mobility_nonneg (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    0 ≤ mobility f t := mul_nonneg (hf t).1 (sub_nonneg.mpr (hf t).2)

private theorem lift_gain (hd : 0 ≤ d) (hs : 2 * d ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x + d * (x * (1 - x)) ≤ lift (2 * d) x := by
  have h₁ : d * exp (2 * d) ≤ exp (2 * d) - 1 := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * d))
      (show 0 ≤ 1 - d by linarith only [hs])
    linarith only [he, mul_nonneg hd (sub_nonneg.mpr hs)]
  have h₂ : 1 + (exp (2 * d) - 1) * x ≤ exp (2 * d) := by
    have h := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (show 0 ≤ 2 * d by positivity))
    linarith only [mul_le_of_le_one_right h hx.2]
  have he := (mul_le_mul_of_nonneg_left h₂ hd).trans h₁
  apply (le_div_iff₀ (denom_pos _ hx)).mpr
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]

private theorem midpoint (hd : 0 ≤ d) (hs : 2 * d ≤ 1) (hab : a + d ≤ b - d)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers (2 * d) f g) :
    area (a + d) (b - d) f + d * area (a + d) (b - d) (mobility f) ≤
      area a (b - 2 * d) g := by
  calc
    _ = area a (b - 2 * d) (advance d (f + d • mobility f)) := by
      rw [area_shift, show b - 2 * d + d = b - d by ring, map_add, map_smul, smul_eq_mul]
    _ ≤ _ := by
      apply area_mono (by linarith only [hab])
      intro t _
      have he := hc t d ⟨hd, by linarith only [hd]⟩
      rw [show 2 * d - d = d by ring, min_self] at he
      exact (lift_gain hd hs (hf (t + d))).trans he

theorem edges_cap (hd : 0 ≤ d) (hf : ∀ t, f t ≤ 1) (a b : ℝ) :
    edges f d a b ≤ 2 * d := by
  unfold edges
  linarith only [area_cap hf (show a ≤ a + d by linarith only [hd]),
    area_cap hf (show b - d ≤ b by linarith only [hd])]

/-- This estimate holds for every interior interval of length at least
one window width, with the same shortfall `δ`. -/
theorem boundary_bound (hd : 0 ≤ d) (hs : 2 * d ≤ 1) (ha : 0 ≤ a)
    (hab : a + d ≤ b - d) (hb : b ≤ L) (hR : L ≤ R)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers (2 * d) f g)
    (hδ : 2 * d * δ + (area 0 R g - area 0 R f) ≤
      2 * d * (1 - exp (-area L R f))) :
    2 * d * remaining δ f (a + d) (b - d) ≤ edges f d a b := by
  have h0 : 0 ≤ 2 * d := by positivity
  have hp := area_mono (u := f) (v := g) ha (fun t _ => hc.dominates h0 t)
  have hm := midpoint hd hs hab hf hc
  have ht := tail_bound h0 (hb.trans hR) hf hc
  have he := area_nested (fun t => (hf t).1) hb (le_refl R)
  have hq := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg he)) 1) h0
  unfold remaining edges
  linarith only [hp, hm, ht, hq, hδ,
    area_split g 0 a (b - 2 * d), area_split g 0 (b - 2 * d) R,
    area_split f 0 a (a + d), area_split f 0 (a + d) (b - d),
    area_split f 0 (b - d) b, area_split f 0 b R]

end EntropySubgroups.Window
