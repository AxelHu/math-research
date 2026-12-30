module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-!
# The directional cost outside a triangle

For one direction the vertices project to a,b,c and the auxiliary site
projects to s. Count only lines splitting the vertices, with the site
on the singleton side. Replacing negative barycentric coefficients by
zero and renormalizing simultaneously decreases this charge in every
direction. This works even when two coefficients are negative.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle

/-- Length of thresholds putting a and s on one side, b and c on
the other. The two terms give the two possible orientations. -/
def exposure (a b c s : ℝ) : ℝ :=
  max 0 (min b c - max a s) + max 0 (min a s - max b c)

theorem exposure_nonneg (a b c s : ℝ) : 0 ≤ exposure a b c s :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

/-- Total length charged by the three disjoint cut families. -/
def charge (a b c s : ℝ) : ℝ :=
  exposure a b c s + exposure b c a s + exposure c a b s

/-- The directional distance sum minus half the projected perimeter. -/
def excess (a b c t : ℝ) : ℝ :=
  |t-a| + |t-b| + |t-c| - (|a-b| + |b-c| + |c-a|)/2

theorem charge_sorted {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (s : ℝ) :
    charge a b c s = max 0 (b - max a s) + max 0 (min c s - b) := by
  have hac := hab.trans hbc
  simp only [charge,exposure,min_eq_left hab,min_eq_left hbc,min_eq_right hac,
    max_eq_right hab,max_eq_right hbc,max_eq_left hac]
  have h₁ : min a s - c ≤ 0 := sub_nonpos.mpr ((min_le_left _ _).trans hac)
  have h₂ : a - max b s ≤ 0 := sub_nonpos.mpr (hab.trans (le_max_left _ _))
  have h₃ : min b s - c ≤ 0 := sub_nonpos.mpr ((min_le_left _ _).trans hbc)
  have h₄ : a - max c s ≤ 0 := sub_nonpos.mpr (hac.trans (le_max_left _ _))
  rw [max_eq_left h₁,max_eq_left h₂,max_eq_left h₃,max_eq_left h₄]
  simp

theorem excess_sorted {a b c t : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hat : a ≤ t) (htc : t ≤ c) : excess a b c t = |t-b| := by
  rw [excess,abs_of_nonneg (sub_nonneg.mpr hat),abs_of_nonpos (sub_nonpos.mpr htc),
    abs_of_nonpos (sub_nonpos.mpr hab),abs_of_nonpos (sub_nonpos.mpr hbc),
    abs_of_nonneg (sub_nonneg.mpr (hab.trans hbc))]
  ring

/-- Affine weight after discarding negative coefficients. -/
def positiveMass (u v w : ℝ) : ℝ := max u 0 + max v 0 + max w 0

theorem positiveMass_ge {u v w : ℝ} (hs : u+v+w=1) : 1 ≤ positiveMass u v w :=
  hs ▸ add_le_add (add_le_add (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)

theorem projection_sorted {a b c u v w s t : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hu : u+v+w=1) (hs : s = u*a + v*b + w*c)
    (ht : positiveMass u v w * t = max u 0*a + max v 0*b + max w 0*c) :
    excess a b c t ≤ charge a b c s := by
  have hp := positiveMass_ge hu
  have hp' : 0 < positiveMass u v w := lt_of_lt_of_le zero_lt_one hp
  have hat : a ≤ t := by
    apply le_of_mul_le_mul_left _ hp'
    rw [ht,positiveMass,add_mul,add_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (le_max_right _ _)))
      (mul_le_mul_of_nonneg_left (hab.trans hbc) (le_max_right _ _))
  have htc : t ≤ c := by
    apply le_of_mul_le_mul_left _ hp'
    rw [ht,positiveMass,add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hab.trans hbc) (le_max_right _ _))
      (mul_le_mul_of_nonneg_left hbc (le_max_right _ _))) le_rfl
  rw [excess_sorted hab hbc hat htc,charge_sorted hab hbc]
  have h₁ : positiveMass u v w * (t-b) =
      max u 0 * (a-b) + max w 0 * (c-b) := by
    rw [mul_sub,ht,positiveMass]
    ring
  have h₂ : s-b = u * (a-b) + w * (c-b) := by
    rw [hs]
    linarith only [congrArg (fun r : ℝ => r*b) hu]
  rcases lt_trichotomy t b with h | h | h
  · have hu' : 0 ≤ u := by
      by_contra! hn
      rw [max_eq_right hn.le,zero_mul,zero_add] at h₁
      exact (mul_neg_of_pos_of_neg hp' (sub_neg.mpr h)).not_ge
        (h₁.symm ▸ mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hbc))
    have hst : s ≤ t := by
      rw [max_eq_left hu'] at h₁
      have hm := mul_le_mul_of_nonneg_right (le_max_left w (0 : ℝ)) (sub_nonneg.mpr hbc)
      have hl := mul_le_mul_of_nonpos_right hp (sub_nonpos.mpr h.le)
      linarith only [h₁,h₂,hm,hl]
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
    apply le_add_of_le_of_nonneg _ (le_max_left _ _)
    apply le_max_of_le_right
    linarith only [max_le hat hst]
  · rw [h,sub_self,abs_zero]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · have hw' : 0 ≤ w := by
      by_contra! hn
      rw [max_eq_right hn.le,zero_mul,add_zero] at h₁
      exact (mul_pos hp' (sub_pos.mpr h)).not_ge
        (h₁.symm ▸ mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (sub_nonpos.mpr hab))
    have hts : t ≤ s := by
      rw [max_eq_left hw'] at h₁
      have hm := mul_le_mul_of_nonpos_right (le_max_left u (0 : ℝ)) (sub_nonpos.mpr hab)
      have hl := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h.le)
      linarith only [h₁,h₂,hm,hl]
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact le_add_of_nonneg_of_le (le_max_left _ _)
      (le_max_of_le_right (sub_le_sub_right (le_min htc hts) b))

theorem exposure_swap (a b c s : ℝ) : exposure a b c s = exposure a c b s := by
  rw [exposure,min_comm b c,max_comm b c]
  rfl

theorem charge_swap (a b c s : ℝ) : charge a b c s = charge b a c s := by
  unfold charge
  rw [exposure_swap a,exposure_swap b,exposure_swap c]
  ac_rfl

theorem excess_swap (a b c t : ℝ) : excess a b c t = excess b a c t := by
  unfold excess
  rw [abs_sub_comm a b,abs_sub_comm b c,abs_sub_comm c a]
  ring

theorem charge_rotate (a b c s : ℝ) : charge a b c s = charge c a b s := by
  unfold charge
  ac_rfl

theorem excess_rotate (a b c t : ℝ) : excess a b c t = excess c a b t := by
  unfold excess
  ring

/-- Normalizing the positive coefficients gives a single point whose
projected excess is at most the charge in every direction. -/
theorem projection_bound {a b c u v w s t : ℝ}
    (hu : u+v+w=1) (hs : s = u*a + v*b + w*c)
    (ht : positiveMass u v w * t = max u 0*a + max v 0*b + max w 0*c) :
    excess a b c t ≤ charge a b c s := by
  unfold positiveMass at ht
  wlog hab : a ≤ b generalizing a b u v
  · rw [charge_swap,excess_swap]
    exact this (a := b) (b := a) (u := v) (v := u)
      (by linarith) (by linarith) (by linarith) (le_of_not_ge hab)
  rcases le_total b c with hbc|hcb
  · exact projection_sorted hab hbc hu hs ht
  rcases le_total c a with hca|hac
  · rw [charge_rotate,excess_rotate]
    exact projection_sorted (u := w) (v := u) (w := v) hca hab
      (by linarith) (by linarith) (by unfold positiveMass; linarith)
  rw [charge_rotate,excess_rotate,charge_swap,excess_swap]
  exact projection_sorted (u := u) (v := w) (w := v) hac hcb
    (by linarith) (by linarith) (by unfold positiveMass; linarith)

/-- For a point of the triangle the charge at a vertex is the directional
distance from the auxiliary point to the opposite edge. -/
theorem exposure_inside {a b c s : ℝ}
    (hl : min a (min b c) ≤ s) (hh : s ≤ max a (max b c)) :
    exposure a b c s = (|s-b| + |s-c| - |b-c|)/2 := by
  wlog hbc : b ≤ c generalizing b c
  · rw [exposure_swap,add_comm,abs_sub_comm b c]
    exact this (b := c) (c := b)
      (by rwa [min_comm c b]) (by rwa [max_comm c b]) (le_of_not_ge hbc)
  rw [min_eq_left hbc,min_le_iff] at hl
  rw [max_eq_right hbc,le_max_iff] at hh
  rw [exposure,min_eq_left hbc,max_eq_right hbc,abs_of_nonpos (sub_nonpos.mpr hbc)]
  rcases lt_or_ge s b with hs | hb
  · have ha := hl.resolve_right hs.not_ge
    have h := hs.le.trans hbc
    rw [max_eq_right ha,min_eq_left ha,max_eq_right (sub_nonneg.mpr hs.le),
      max_eq_left (sub_nonpos.mpr (ha.trans h)),abs_of_nonpos (sub_nonpos.mpr hs.le),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr (hb.trans (le_max_right a s))),
      abs_of_nonneg (sub_nonneg.mpr hb)]
    rcases le_or_gt s c with hc | hc
    · rw [max_eq_left (sub_nonpos.mpr ((min_le_right a s).trans hc)),
        abs_of_nonpos (sub_nonpos.mpr hc)]
      ring
    · have ha := hh.resolve_right hc.not_ge
      rw [min_eq_right ha,max_eq_right (sub_nonneg.mpr hc.le),
        abs_of_nonneg (sub_nonneg.mpr hc.le)]
      ring

theorem convex_bounds {a b c u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1) :
    min a (min b c) ≤ u*a + v*b + w*c ∧ u*a + v*b + w*c ≤ max a (max b c) := by
  let s := u*a + v*b + w*c
  have hlo : min a (min b c) ≤ s := by
    let l := min a (min b c)
    calc
      l = u*l + v*l + w*l := by rw [← add_mul,← add_mul,hs,one_mul]
      _ ≤ s := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
          (mul_le_mul_of_nonneg_left (min_le_of_right_le (min_le_left _ _)) hv))
        (mul_le_mul_of_nonneg_left (min_le_of_right_le (min_le_right _ _)) hw)
  have hhi : s ≤ max a (max b c) := by
    let h := max a (max b c)
    calc
      s ≤ u*h + v*h + w*h :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) hv))
        (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) hw)
      _ = h := by rw [← add_mul,← add_mul,hs,one_mul]
  exact ⟨hlo,hhi⟩

theorem charge_inside {a b c u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1) :
    charge a b c (u*a + v*b + w*c) = excess a b c (u*a + v*b + w*c) := by
  let s := u*a + v*b + w*c
  obtain ⟨hlo,hhi⟩ := convex_bounds (a := a) (b := b) (c := c) hu hv hw hs
  have h₁ : min b (min c a) ≤ s := by rwa [← min_assoc,min_comm]
  have h₂ : min c (min a b) ≤ s := by rwa [min_comm, min_assoc]
  have h₃ : s ≤ max b (max c a) := by rwa [← max_assoc,max_comm]
  have h₄ : s ≤ max c (max a b) := by rwa [max_comm,max_assoc]
  change charge a b c s = excess a b c s
  rw [charge,exposure_inside hlo hhi,exposure_inside h₁ h₃,exposure_inside h₂ h₄,excess]
  ring

end PhasePrices.Triangle
