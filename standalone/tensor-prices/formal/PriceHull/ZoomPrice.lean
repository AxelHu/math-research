module

public import PriceHull.ZoomCN
public import PriceHull.Prices

/-!
# Constructing simultaneous limit prices

Only a finite weighted movement bound and vanishing on collapsed lists
are used to pass to the limit. The contraction and product laws of the
spectral system are separate from this metric calculation.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set Filter Topology

variable {U S X : Type} [MetricSpace X] [Fintype S] {o : X}

/-- The transport estimate (ATG, Equation (3.1)). -/
def Transport (P : Prices U S X) : Prop :=
  ∀ A, ∃ w : S → ℝ, ∀ p q,
    |P A p - P A q| ≤ ∑ i, w i * dist (p i) (q i)

def curvePrice (P : Prices U S X) (A : U) (p : S → ℝ → X) (t : ℝ) :=
  P A (fun i => p i t) / t

def zoomPrice (P : Prices U S X) (o : X) : Prices U S (Zoom o) :=
  fun A p => limUnder zoomFilter (curvePrice P A (fun i => (representative (p i)).path))

theorem limit_transport_sum {p q : S → ℝ → X}
    (hp : ∀ i, Controlled o (p i)) (hq : ∀ i, Controlled o (q i)) (w : S → ℝ) :
    Tendsto (fun t => ∑ i, w i * (dist (p i t) (q i t) / t)) zoomFilter
      (𝓝 (∑ i, w i * dist (zoomPoint o (p i)) (zoomPoint o (q i)))) :=
  tendsto_finsetSum _ (fun i _ => (zoom_limit (hp i) (hq i)).const_mul (w i))

variable {P : Prices U S X}

private theorem scaled_transport {A : U} {w : S → ℝ}
    (hw : ∀ p q, |P A p - P A q| ≤ ∑ i, w i * dist (p i) (q i))
    (p q : S → ℝ → X) {t : ℝ} (ht : 0 < t) :
    |curvePrice P A p t - curvePrice P A q t| ≤
      ∑ i, w i * (dist (p i t) (q i t) / t) := by
  simp only [curvePrice, ← sub_div, abs_div, abs_of_pos ht, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hw _ _) ht.le

theorem curve_price_limit (hc : ∀ A x, P A (fun _ => x) = 0)
    (hm : Transport P) (A : U) {p : S → ℝ → X} (hp : ∀ i, Controlled o (p i)) :
    Tendsto (curvePrice P A p) zoomFilter (𝓝 (limUnder zoomFilter (curvePrice P A p))) := by
  obtain ⟨w,hw⟩ := hm A
  let q : S → ℝ → X := fun _ _ => o
  have hq : ∀ i, Controlled o (q i) := fun _ => ⟨0,by simp [q]⟩
  let c := (∑ i, w i * dist (zoomPoint o (p i)) (zoomPoint o (q i))) + 1
  have he := (limit_transport_sum hp hq w).eventually
    (gt_mem_nhds (show _ < c from lt_add_one _))
  apply bounded_zoom_limit (a := -c) (b := c)
  filter_upwards [he, zoom_pos] with t ht hpos
  have h := (scaled_transport hw p q hpos).trans (le_of_lt ht)
  have hz : curvePrice P A q t = 0 := by unfold curvePrice q; rw [hc, zero_div]
  rw [hz, sub_zero] at h
  exact abs_le.mp h

theorem curve_price_congr (hm : Transport P) (A : U)
    {p q : S → ℝ → X} (hp : ∀ i, Controlled o (p i)) (hq : ∀ i, Controlled o (q i))
    (he : ∀ i, zoomPoint o (p i) = zoomPoint o (q i)) :
    Tendsto (fun t => curvePrice P A p t - curvePrice P A q t) zoomFilter (𝓝 0) := by
  obtain ⟨w,hw⟩ := hm A
  have h := limit_transport_sum hp hq w
  simp only [he, dist_self, mul_zero, Finset.sum_const_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h
  filter_upwards [zoom_pos] with t ht
  simpa only [Real.dist_eq, sub_zero] using scaled_transport hw p q ht

theorem zoom_price_limit (C : CN X) (o : X) (hc : ConvexPrices C P) (hm : Transport P) :
    PriceLimit (pointedTangent C o) P (zoomPrice P o) := by
  intro A p hp
  let q := fun i => (representative (zoomPoint o (p i))).path
  have hq : ∀ i, Controlled o (q i) := fun i => (representative _).bound
  have h := (curve_price_congr hm A hp hq (fun i => (zoom_repr _).symm)).add
    (curve_price_limit hc.collapse hm A hq)
  simp only [zero_add, sub_add_cancel] at h
  exact h

end PhasePrices.Hull
