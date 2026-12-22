import EntropySubgroups.Window.Boundary

/-!
# Paying for large boundary values

Each input value on a strip is bounded by every output value on
the immediately preceding strip. The area of that preceding strip
therefore controls the loss in replacing `f * (1-f)` by `f`.
-/

open EntropyIncrements Filter Real
open scoped Topology
noncomputable section

namespace EntropySubgroups.Window

variable {a b d δ : ℝ} {f g : Curve}

theorem edges_split (f : Curve) (d a b : ℝ) :
    area a b f = edges f d a b + area (a + d) (b - d) f := by
  unfold edges
  linarith only [area_split f a (a + d) (b - d), area_split f a (b - d) b]

theorem edges_nonneg (hd : 0 ≤ d) (hf : ∀ t, 0 ≤ f t) (a b : ℝ) :
    0 ≤ edges f d a b :=
  add_nonneg (area_nonneg (le_add_of_nonneg_right hd) hf)
    (area_nonneg (sub_le_self _ hd) hf)

private theorem strip_bound (hd : 0 ≤ d) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1)
    (hc : Covers (2 * d) f g) (a : ℝ) :
    (d - area (a - d) a g) * area a (a + d) f ≤ d * area a (a + d) (mobility f) := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc a (a + d)) : f x * d ≤ area (a - d) a g := by
    calc
      _ = area (a - d) a (f x • (1 : Curve)) := by
        rw [map_smul, smul_eq_mul, area_one, sub_sub_cancel]
      _ ≤ _ := by
        apply area_mono (sub_le_self _ hd)
        intro t ht
        have hu : x - t ∈ Set.Icc 0 (2 * d) := by
          constructor <;> linarith only [hx.1, hx.2, ht.1, ht.2]
        have he := hc.shift hf t (x - t) hu
        rw [add_sub_cancel] at he
        change f x * 1 ≤ g t
        rwa [mul_one]
  have h := area_mono (u := (d - area (a - d) a g) • f)
    (v := d • mobility f) (show a ≤ a + d from le_add_of_nonneg_right hd)
    (fun t ht => by
      change (d - area (a - d) a g) * f t ≤ d * (f t * (1 - f t))
      linarith only [mul_le_mul_of_nonneg_right (hp t ht) (hf t).1])
  simpa only [map_smul, smul_eq_mul] using h

private theorem two_strips (hd : 0 ≤ d) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1)
    (hc : Covers (2 * d) f g) (a b : ℝ) :
    (d - edges g d (a - d) (b - d)) * edges f d a b ≤ d * edges (mobility f) d a b := by
  have hg (t : ℝ) := (hf t).1.trans (hc.dominates (by positivity) t)
  have hl := strip_bound hd hf hc a
  have hr := strip_bound hd hf hc (b - d)
  rw [sub_add_cancel] at hr
  have hp := area_nonneg (le_add_of_nonneg_right hd : a ≤ a + d) (fun t => (hf t).1)
  have hq := area_nonneg (sub_le_self b hd) (fun t => (hf t).1)
  have hu := area_nonneg (sub_le_self a hd) hg
  have hv := area_nonneg (sub_le_self (b - d) hd) hg
  simp only [edges, sub_add_cancel]
  linarith only [hl, hr, mul_nonneg hp hv, mul_nonneg hq hu]

private theorem exp_discount {d w x y : ℝ}
    (hd : d ≤ 1) (hw : 0 ≤ w) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hg : w ≤ d → (1 + (d - w)) * x ≤ y) :
    x ≤ exp (-d / 2 + w / 2) * y := by
  rcases le_total d w with he | he
  · exact hxy.trans (le_mul_of_one_le_left (hx.trans hxy)
      (Real.one_le_exp_iff.mpr (by linarith only [he])))
  have hpos : 0 ≤ 1 + (d - w) := by linarith only [he]
  have hdiscount : 1 ≤ exp (-d / 2 + w / 2) * (1 + (d - w)) := by
    have hd' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d / 2 + w / 2)) hpos
    have he' := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 1 - (d - w) by linarith only [hd, hw])
    linarith only [hd', he']
  exact (le_mul_of_one_le_left hx hdiscount).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hg he) (exp_pos _).le))

/-- For a simultaneous inward step the two preceding strips are the
boundary strips of the interval shifted to the left by `d`. -/
theorem remaining_step (hd : 0 < d) (hs : 2 * d ≤ 1) (hab : a + d ≤ b - d)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers (2 * d) f g)
    (hδ : 0 ≤ δ) (hbound : 2 * d * remaining δ f (a + d) (b - d) ≤ edges f d a b) :
    remaining δ f (a + d) (b - d) ≤
      exp (-d / 2 + edges g d (a - d) (b - d) / 2) * remaining δ f a b := by
  have hg (t : ℝ) := (hf t).1.trans (hc.dominates (by positivity) t)
  have hmob := mobility_nonneg hf
  have he : remaining δ f a b =
      remaining δ f (a + d) (b - d) + edges (mobility f) d a b / 2 := by
    unfold remaining
    linarith only [edges_split (mobility f) d a b]
  apply exp_discount (by linarith only [hs]) (edges_nonneg hd.le hg _ _)
  · exact add_nonneg hδ (div_nonneg (area_nonneg hab hmob) (by norm_num))
  · have hp := div_nonneg (edges_nonneg hd.le hmob a b) (by norm_num : (0:ℝ) ≤ 2)
    exact (le_add_of_nonneg_right hp).trans_eq he.symm
  intro hw
  have hmain := (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hw)).trans
    (two_strips hd.le hf hc a b)
  rw [he]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hmain]

end EntropySubgroups.Window
