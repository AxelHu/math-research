import HolomorphicSpectra.Corner

/-!
# Recover the stationary value from the uncapped pressure

The proof separates at one vertical line by comparing pairs of points.
It also treats an endpoint optimum approached only as the price goes
to infinity. No positivity or normalization of either coordinate is needed.
-/

noncomputable section
namespace HolomorphicSpectra
open Set

variable {A : Set Point} {d s c u v : ℝ} {x y : Point}

theorem cross_cap (h : IsCompact A) (e : stationary A d c = d - c * s)
    (hx : x ∈ A) (hy : y ∈ A) (lo : x.1 < d) (hi : d < y.1) :
    c * (s - x.2) / (d - x.1) ≤ c * (y.2 - s) / (y.1 - d) := by
  let r := (d - x.1) / (y.1 - x.1)
  have hxy := sub_pos.mpr (lo.trans hi)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr lo.le) hxy.le
  have hr' : r ≤ 1 := (div_le_one hxy).mpr (by linarith only [hi])
  have hm := convex_convexHull ℝ A (subset_convexHull ℝ A hx) (subset_convexHull ℝ A hy)
    (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r)
  have ex : r * (y.1 - x.1) = d - x.1 := div_mul_cancel₀ _ hxy.ne'
  have he : (1-r) * x.1 + r * y.1 = d := by linarith only [ex]
  have b := (le_stationary h hm d c).trans_eq e
  change min d ((1-r) * x.1 + r * y.1) - c * ((1-r) * x.2 + r * y.2) ≤ d - c * s at b
  rw [he, min_self] at b
  apply (div_le_div_iff₀ (sub_pos.mpr lo) (sub_pos.mpr hi)).mpr
  linarith only [mul_le_mul_of_nonneg_right b hxy.le,
    congrArg (fun z => c * (y.2 - x.2) * z) ex]

def slopesBelow (A : Set Point) (d c s : ℝ) : Set ℝ :=
  insert 0 ((fun x : Point => c * (s - x.2) / (d - x.1)) '' {x ∈ A | x.1 < d})

theorem barrier (h : IsCompact A) (e : stationary A d c = d - c * s) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, θ * (x.1 - d) ≤ c * (x.2 - s) := by
  have bd : ∀ x ∈ A, min d x.1 - c * x.2 ≤ d - c * s :=
    fun _ hx => (le_stationary h (subset_convexHull ℝ A hx) d c).trans_eq e
  let T := slopesBelow A d c s
  have hz : (0 : ℝ) ∈ T := mem_insert _ _
  have top : ∀ r ∈ T, r ≤ 1 := by
    rintro r (rfl | ⟨x, ⟨hx, hl⟩, rfl⟩)
    · exact zero_le_one
    have b := bd x hx
    rw [min_eq_right hl.le] at b
    exact (div_le_one (sub_pos.mpr hl)).mpr (by linarith only [b])
  have base := le_csSup (show BddAbove T from ⟨1, top⟩) hz
  refine ⟨sSup T, ⟨base, csSup_le ⟨0, hz⟩ top⟩, ?_⟩
  intro x hx
  rcases lt_trichotomy x.1 d with lo | mid | hi
  · have m : c * (s - x.2) / (d - x.1) ∈ T :=
      Or.inr (mem_image_of_mem _ (show x ∈ {x ∈ A | x.1 < d} from ⟨hx, lo⟩))
    have a := le_csSup (show BddAbove T from ⟨1, top⟩) m
    linarith only [(div_le_iff₀ (sub_pos.mpr lo)).mp a]
  · have b := bd x hx
    rw [mid, min_self] at b
    rw [mid, sub_self, mul_zero]
    linarith only [b]
  apply (le_div_iff₀ (sub_pos.mpr hi)).mp
  apply csSup_le ⟨0, hz⟩
  rintro r (rfl | ⟨y, ⟨hy, hl⟩, rfl⟩)
  · have b := bd x hx
    rw [min_eq_left hi.le] at b
    exact div_nonneg (by linarith only [b]) (sub_nonneg.mpr hi.le)
  exact cross_cap h e hy hx hl hi

theorem quotient_bound (h : IsCompact A) (ne : A.Nonempty) (hc : 0 < c) (hv : c ≤ v)
    (e : stationary A d c = d - c * s) : quotient A d v ≤ s := by
  have hq : pressure A v = d - v * quotient A d v := by
    unfold quotient
    rw [mul_div_cancel₀ _ (hc.trans_le hv).ne']
    ring
  have hi : ∀ x ∈ A, line v x ≤ d - v * quotient A d v := by
    intro x hx
    rw [← hq]
    exact le_pressure h hx v
  have b := supporting_upper ne hc.le hv hi
  rw [e] at b
  apply le_of_mul_le_mul_left _ hc
  linarith only [b]

theorem quotient_near (h : IsCompact A) (ne : A.Nonempty) (hc : 0 < c)
    (e : stationary A d c = d - c * s) {b : ℝ} (hb : b < s) :
    ∃ v ≥ c, b < quotient A d v := by
  obtain ⟨θ, ht, hd⟩ := barrier h e
  rcases ht.1.eq_or_lt with e0 | hp
  · subst θ
    obtain ⟨y, _, hm⟩ := h.exists_isMaxOn ne continuous_fst.continuousOn
    obtain ⟨v, hv⟩ := exists_gt (max c ((y.1 - d) / (s - b)))
    have hcv := (le_max_left _ _).trans hv.le
    have hvs := (div_lt_iff₀ (sub_pos.mpr hb)).mp ((le_max_right _ _).trans_lt hv)
    refine ⟨v, hcv, (lt_div_iff₀ (hc.trans_le hcv)).mpr ?_⟩
    obtain ⟨x, hx, ex, _⟩ := pressure_attained h ne v
    have gx : s ≤ x.2 := by
      apply le_of_mul_le_mul_left _ hc
      linarith only [hd x hx]
    rw [ex, line]
    linarith only [hvs, show x.1 ≤ y.1 from hm hx, mul_le_mul_of_nonneg_left gx (hc.le.trans hcv)]
  have hv : c ≤ c / θ := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hc.le ht.2)
  refine ⟨c / θ, hv, lt_of_lt_of_le hb ?_⟩
  apply (le_div_iff₀ (hc.trans_le hv)).mpr
  obtain ⟨x, hx, ex, _⟩ := pressure_attained h ne (c / θ)
  rw [ex, line]
  apply le_of_mul_le_mul_right _ hp
  have m := div_mul_cancel₀ c hp.ne'
  linarith only [hd x hx, congrArg (fun z => z * (s - x.2)) m]

theorem duality (h : IsCompact A) (ne : A.Nonempty) (d : ℝ) (hc : 0 < c) :
    stationary A d c = d - c * sSup (quotient A d '' Ici c) := by
  let s := (d - stationary A d c) / c
  have e : stationary A d c = d - c * s := by
    unfold s
    rw [mul_div_cancel₀ _ hc.ne']
    ring
  have top : ∀ z ∈ quotient A d '' Ici c, z ≤ s := by
    rintro _ ⟨v, hv, rfl⟩
    exact quotient_bound h ne hc hv e
  have eq : sSup (quotient A d '' Ici c) = s := by
    apply le_antisymm (csSup_le ((nonempty_Ici).image _) top)
    by_contra! hb
    obtain ⟨v, hv, lt⟩ := quotient_near h ne hc e hb
    exact (not_le_of_gt lt) (le_csSup ⟨s, top⟩ (mem_image_of_mem _ hv))
  rw [eq, ← e]

end HolomorphicSpectra
