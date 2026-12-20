import HolomorphicSpectra.Values

/-!
# The condition for a strict gap

A supporting line must meet the compact set on both sides of the
cap. Its intersection with the vertical line through the cap
must be missing from that set. The cost need not be normalized.
-/

noncomputable section
namespace HolomorphicSpectra
open Set

structure Contact (A : Set Point) (d u s : ℝ) : Prop where
  positive : 0 < u
  support : ∀ x ∈ A, line u x ≤ d - u * s
  left : ∃ x ∈ A, x.1 < d ∧ line u x = d - u * s
  right : ∃ x ∈ A, d < x.1 ∧ line u x = d - u * s
  missing : (d, s) ∉ A

variable {A : Set Point} {c d u s : ℝ} {x : Point}

theorem cap_bound (hc : 0 ≤ c) (hu : c ≤ u) (hx : line u x ≤ d - u * s) :
    capped d c x ≤ d - c * s := by
  unfold capped
  unfold line at hx
  rcases le_total x.2 s with h | h
  · nlinarith only [hx, min_le_right d x.1,
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  · linarith only [min_le_left d x.1, mul_le_mul_of_nonneg_left h hc]

theorem strict_cap_bound (hc : 0 < c) (hu : c < u)
    (hx : line u x ≤ d - u * s) (hn : x ≠ (d, s)) :
    capped d c x < d - c * s := by
  unfold capped
  unfold line at hx
  rcases lt_trichotomy x.2 s with h | h | h
  · nlinarith only [hx, min_le_right d x.1,
      mul_pos (sub_pos.mpr hu) (sub_pos.mpr h)]
  · rw [h] at hx ⊢
    have hx' : x.1 ≠ d := fun e => hn (Prod.ext e h)
    have lt : x.1 < d := lt_of_le_of_ne (by linarith only [hx]) hx'
    linarith only [min_le_right d x.1, lt]
  · linarith only [min_le_left d x.1, mul_lt_mul_of_pos_left h hc]

theorem supporting_upper (ne : A.Nonempty) (hc : 0 ≤ c) (hu : c ≤ u)
    (hs : ∀ x ∈ A, line u x ≤ d - u * s) :
    stationary A d c ≤ d - c * s :=
  stationary_le ne fun x hx => cap_bound hc hu (hull_line_bound hs x hx)

theorem left_cost (hu : 0 < u) (h : x.1 < d) (e : line u x = d - u * s) :
    x.2 < s := by
  unfold line at e
  by_contra! h'
  linarith only [e, h, mul_le_mul_of_nonneg_left h' hu.le]

theorem right_cost (hu : 0 < u) (h : d < x.1) (e : line u x = d - u * s) :
    s < x.2 := by
  unfold line at e
  by_contra! h'
  linarith only [e, h, mul_le_mul_of_nonneg_left h' hu.le]

namespace Contact

theorem nonempty (g : Contact A d u s) : A.Nonempty := by
  obtain ⟨x, hx, _⟩ := g.left
  exact ⟨x, hx⟩

theorem in_hull (g : Contact A d u s) : (d, s) ∈ convexHull ℝ A := by
  obtain ⟨x, hx, xlo, ex⟩ := g.left
  obtain ⟨y, hy, yhi, ey⟩ := g.right
  let r := (d - x.1) / (y.1 - x.1)
  have hxy := sub_pos.mpr (xlo.trans yhi)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr xlo.le) hxy.le
  have hr' : r ≤ 1 := (div_le_one hxy).mpr (by linarith only [yhi])
  have hx' : x ∈ convexHull ℝ A := subset_convexHull ℝ A hx
  have hy' : y ∈ convexHull ℝ A := subset_convexHull ℝ A hy
  have hm := convex_convexHull ℝ A hx' hy' (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r)
  have h1 : (1-r) * x.1 + r * y.1 = d := by
    have eq : r * (y.1 - x.1) = d - x.1 := div_mul_cancel₀ _ hxy.ne'
    linarith only [eq]
  have h2 : (1-r) * x.2 + r * y.2 = s := by
    apply mul_left_cancel₀ g.positive.ne'
    unfold line at ex ey
    linarith only [congrArg (fun a : ℝ => (1-r) * a) ex,
      congrArg (fun a : ℝ => r * a) ey, h1]
  have he : (1-r) • x + r • y = (d,s) := Prod.ext h1 h2
  exact he ▸ hm

theorem value (g : Contact A d u s) (h : IsCompact A) (hc : 0 ≤ c) (hu : c ≤ u) :
    stationary A d c = d - c * s := by
  apply le_antisymm (supporting_upper g.nonempty hc hu g.support)
  simpa only [capped, min_self] using le_stationary h g.in_hull d c

theorem strict (g : Contact A d u s) (h : IsCompact A) (hc : 0 < c) (hu : c < u) :
    Strict A d c := by
  obtain ⟨x, hx, ex, _⟩ := spatial_attained h g.nonempty d c
  unfold Strict
  rw [g.value h hc.le hu.le, ex]
  exact strict_cap_bound hc hu (g.support x hx) (fun e => g.missing (e ▸ hx))

theorem pressure_value (g : Contact A d u s) (h : IsCompact A) :
    pressure A u = d - u * s := by
  obtain ⟨x, hx, _, he⟩ := g.left
  exact le_antisymm (pressure_le g.nonempty g.support) (he.symm.trans_le (le_pressure h hx u))

theorem after (g : Contact A d u s) (h : IsCompact A) (hu : u ≤ c) :
    spatial A d c = pressure A c ∧ stationary A d c = pressure A c := by
  have hlo : pressure A c ≤ spatial A d c := by
    apply pressure_le g.nonempty
    intro y hy
    rcases le_or_gt y.1 d with hlow | hhigh
    · simpa only [capped, min_eq_right hlow, line] using le_spatial h hy d c
    obtain ⟨x, hx, hl, ex⟩ := g.left
    have hs := g.support y hy
    have hxs := left_cost g.positive hl ex
    have hys : s ≤ y.2 := by
      unfold line at hs
      by_contra! he
      linarith only [hhigh, hs, mul_lt_mul_of_pos_left he g.positive]
    have hcmp : line c y ≤ capped d c x := by
      unfold line at hs ex ⊢
      unfold capped
      rw [min_eq_right hl.le]
      nlinarith only [hs, ex, mul_nonneg (sub_nonneg.mpr hu)
        (sub_nonneg.mpr (hxs.le.trans hys))]
    exact hcmp.trans (le_spatial h hx d c)
  have hmid := spatial_le_stationary h g.nonempty d c
  have hhi := stationary_le_pressure h g.nonempty d c
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

theorem exact_range (g : Contact A d u s) (h : IsCompact A) (hc : 0 < c) :
    Strict A d c ↔ c < u := by
  refine ⟨fun hg => ?_, g.strict h hc⟩
  by_contra! hu
  obtain ⟨e, e'⟩ := g.after h hu
  exact (ne_of_lt hg) (e.trans e'.symm)

end Contact
end HolomorphicSpectra
