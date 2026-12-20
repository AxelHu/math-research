import AnalyticOverlaps.FieldRechart
import AnalyticOverlaps.FieldEmbedded
import Mathlib.Analysis.Convex.Topology

/-!
# Observation rates after the coordinate change
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*} {Ω I : Set ℂ} {H : ℂ → ℂ} {φ : ι → ℂ → ℂ}
variable {p q : ℕ → List ι} {C : ℝ} {e : ℕ → ℝ}

lemma word_maps (hm : ∀ i, MapsTo (φ i) I I) (p : List ι) : MapsTo (word φ p) I I := by
  induction p with
  | nil => exact mapsTo_id _
  | cons i p ih => exact ih.comp (hm i)

lemma Coordinate.image_convex (h : Coordinate Ω H) (hi : I ⊆ Ω)
    (hc : IsPreconnected I) (hr : ∀ z ∈ I, z.im = 0) : Convex ℝ (H '' I) := by
  have hconn : IsPreconnected (H '' I) := hc.image H (h.image_continuous hi)
  have hconv : Convex ℝ (Complex.re '' (H '' I)) :=
    (hconn.image Complex.re Complex.continuous_re.continuousOn).convex
  have he : Complex.ofReal '' (Complex.re '' (H '' I)) = H '' I := by
    rw [image_image, image_image]
    apply image_congr
    intro z hz
    change ((H z).re : ℂ) = H z
    have hz' : (z.re : ℂ) = z := Complex.ext rfl ((Complex.ofReal_im _).trans (hr _ hz).symm)
    have hm := h.real z.re (by rw [hz']; exact hi hz)
    rw [hz'] at hm
    exact Complex.ext rfl ((Complex.ofReal_im _).trans hm.symm)
  rw [← he]
  exact hconv.linear_image Complex.ofRealLI.toLinearMap

lemma FastOn.rechart (h : FastOn φ p q I C e) (hc : Coordinate Ω H)
    (hi : I ⊆ Ω) (hk : IsCompact I) (hm : ∀ i, MapsTo (φ i) Ω Ω)
    (hm' : ∀ i, MapsTo (φ i) I I) :
    ∃ D, FastOn (fun i => Field.rechart Ω H (φ i)) p q (H '' I) D e := by
  obtain ⟨A, hA, hbound⟩ := compact_upper hk (hc.analytic.mono hi)
  refine ⟨A * C, h.length, mul_pos hA h.constant, ?_, ?_, h.logarithm⟩
  · filter_upwards [h.distinct] with n hn
    intro he
    apply hn
    intro z hz
    have hv := he (mem_image_of_mem H hz)
    rw [hc.word_rechart hm _ (hi hz), hc.word_rechart hm _ (hi hz)] at hv
    exact hc.injective (word_maps hm _ (hi hz)) (word_maps hm _ (hi hz)) hv
  filter_upwards [h.bound] with n hn
  rintro _ ⟨z, hz, rfl⟩
  rw [hc.word_rechart hm _ (hi hz), hc.word_rechart hm _ (hi hz), mul_assoc]
  exact (hbound _ (word_maps hm' _ hz) _ (word_maps hm' _ hz)).trans
    (mul_le_mul_of_nonneg_left (hn z hz) hA.le)

end AnalyticOverlaps.Field
