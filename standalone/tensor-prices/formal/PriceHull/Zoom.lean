module

public import PriceHull.Tangent

/-!
# Constructing the metric limit

This construction realizes the abstract tangent on the separation quotient
of linearly bounded curves. A single ultrafilter is fixed throughout. Curves
may be altered arbitrarily away from a right neighborhood of zero.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set Filter Topology

abbrev zoomFilter : Filter ℝ := (Ultrafilter.of (𝓝[>] (0 : ℝ)) : Filter ℝ)

theorem zoom_near : zoomFilter ≤ 𝓝[>] 0 := Ultrafilter.of_le _

theorem zoom_pos : ∀ᶠ t in zoomFilter, 0 < t :=
  (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).filter_mono zoom_near

theorem bounded_zoom_limit {g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ᶠ t in zoomFilter, g t ∈ Icc a b) :
    Tendsto g zoomFilter (𝓝 (limUnder zoomFilter g)) := by
  let u := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have h' : (u.map g : Filter ℝ) ≤ 𝓟 (Icc a b) := by
    rw [Ultrafilter.coe_map]
    exact le_principal_iff.mpr h
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ h'
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

variable {X : Type} [MetricSpace X] {o : X}

structure ScalePath (o : X) where
  path : ℝ → X
  bound : Controlled o path

theorem pair_control {p q : ℝ → X} (hp : Controlled o p) (hq : Controlled o q) :
    ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (p t) (q t) ≤ c * t := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  refine ⟨a+b, ?_⟩
  filter_upwards [ha,hb] with t ht ht'
  rw [add_mul]
  exact (dist_triangle_right _ _ o).trans (add_le_add ht ht')

def zoomDist (p q : ScalePath o) : ℝ :=
  limUnder zoomFilter fun t => dist (p.path t) (q.path t) / t

theorem zoom_dist_limit (p q : ScalePath o) :
    Tendsto (fun t => dist (p.path t) (q.path t) / t) zoomFilter (𝓝 (zoomDist p q)) := by
  obtain ⟨c,h⟩ := pair_control p.bound q.bound
  apply bounded_zoom_limit (a := 0) (b := c)
  filter_upwards [h.filter_mono zoom_near, zoom_pos] with t ht ht'
  exact ⟨div_nonneg dist_nonneg ht'.le, (div_le_iff₀ ht').mpr ht⟩

instance scalePathMetric : PseudoMetricSpace (ScalePath o) where
  dist := zoomDist
  dist_self p := by
    apply tendsto_nhds_unique (zoom_dist_limit p p)
    simp
  dist_comm p q := by
    apply tendsto_nhds_unique (zoom_dist_limit p q)
    simpa only [dist_comm] using zoom_dist_limit q p
  dist_triangle p q r := by
    apply le_of_tendsto_of_tendsto (zoom_dist_limit p r)
      ((zoom_dist_limit p q).add (zoom_dist_limit q r))
    filter_upwards [zoom_pos] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) ht.le

abbrev Zoom (o : X) := SeparationQuotient (ScalePath o)

def representative (u : Zoom o) : ScalePath o := (SeparationQuotient.surjective_mk u).choose

theorem representative_eq (u : Zoom o) : SeparationQuotient.mk (representative u) = u :=
  (SeparationQuotient.surjective_mk u).choose_spec

def zoomPoint (o : X) (p : ℝ → X) : Zoom o := by
  classical
  exact if h : Controlled o p then SeparationQuotient.mk (ScalePath.mk p h)
    else SeparationQuotient.mk (ScalePath.mk (fun _ => o) ⟨0,by simp⟩)

theorem zoom_mk {p : ℝ → X} (hp : Controlled o p) :
    zoomPoint o p = SeparationQuotient.mk (ScalePath.mk p hp) := by
  unfold zoomPoint
  rw [dite_eq_left hp]

theorem zoom_repr (u : Zoom o) : zoomPoint o (representative u).path = u :=
  (zoom_mk (representative u).bound).trans (representative_eq u)

theorem zoom_limit {p q : ℝ → X} (hp : Controlled o p) (hq : Controlled o q) :
    Tendsto (fun t => dist (p t) (q t) / t) zoomFilter (𝓝 (dist (zoomPoint o p) (zoomPoint o q))) := by
  rw [zoom_mk hp, zoom_mk hq, SeparationQuotient.dist_mk]
  exact zoom_dist_limit ⟨p,hp⟩ ⟨q,hq⟩

theorem repr_limit (u v : Zoom o) :
    Tendsto (fun t => dist ((representative u).path t) ((representative v).path t) / t)
      zoomFilter (𝓝 (dist u v)) := by
  have h := zoom_limit (representative u).bound (representative v).bound
  rwa [zoom_repr, zoom_repr] at h

end PhasePrices.Hull
