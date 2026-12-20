import AnalyticOverlaps.FieldOpen
import AnalyticOverlaps.FieldTransport

/-!
# Conjugating an infinitesimal translation by a fixed branch

The inverse is taken on the full image of Ω. For every compact set,
the same index threshold works for all starting points and all
equations below.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

def conjugated (Ω : Set ℂ) (F : ℂ → ℂ) (U : MapSeq) : MapSeq :=
  fun j z => Function.invFunOn F Ω (U j (F z))

structure TransportOn (Ω : Set ℂ) (F : ℂ → ℂ) (U : MapSeq)
    (T : ℕ → ℂ) (K : Set ℂ) : Prop where
  exact : ∀ᶠ j : ℕ in atTop,
    AnalyticOnNhd ℂ (conjugated Ω F U j) K ∧ MapsTo (conjugated Ω F U j) K Ω ∧
    ∀ z ∈ K, F (conjugated Ω F U j z) = U j (F z)
  limit : TendstoUniformlyOn (fun j z => (conjugated Ω F U j z - z) / T j)
    (inverseDerivative F) atTop K

variable {Ω K : Set ℂ} {F : ℂ → ℂ} {U : MapSeq} {T : ℕ → ℂ} {κ R : ℝ}

theorem Shift.conjugate (h : Shift U T R) (ho : IsOpen Ω) (hΩ : Ω ⊆ closedBall 0 R)
    (hF : Branch Ω F) (hκ : 0 < κ) (hl : LowerOn Ω F κ)
    (hc : IsCompact K) (hk : K ⊆ Ω) : TransportOn Ω F U T K := by
  let H := Function.invFunOn F Ω
  have hi : AnalyticOnNhd ℂ H (F '' Ω) := hl.image_inverse hκ hF ho
  have hfk := hc.image_of_continuousOn (hF.analytic.continuousOn.mono hk)
  obtain ⟨r, C, hj⟩ := uniform_jet hi (hF.open_image ho) hfk (image_mono hk)
  obtain ⟨θ, ht, he⟩ := h.estimate
  have hs : Tendsto (fun j => 2 * ‖T j‖) atTop (𝓝 0) := by
    simpa using h.tends.norm.const_mul 2
  have hm : ∀ᶠ j : ℕ in atTop, AnalyticOnNhd ℂ (U j) (closedBall 0 R) ∧
      ∀ z ∈ K, U j (F z) ∈ F '' Ω ∧
        ‖(conjugated Ω F U j z - z) / T j - inverseDerivative F z‖ ≤
          4 * C * ‖T j‖ + C * θ j := by
    filter_upwards [h.nonzero, he, hs.eventually (gt_mem_nhds hj.radius)] with j htj hj' hr
    refine ⟨hj'.1, ?_⟩
    intro z hz
    have hx := hΩ (hF.maps (hk hz))
    have hh := hj.transport (mem_image_of_mem F hz) htj hr.le (hj'.2.1 _ hx) (hj'.2.2 _ hx)
    have hback : H (F z) = z := (hl.injOn hκ).leftInvOn_invFunOn (hk hz)
    have hder : deriv H (F z) = inverseDerivative F z := hl.inverse_slope hκ hF ho (hk hz)
    rw [hback, hder] at hh
    exact hh
  constructor
  · filter_upwards [hm] with j he'
    have hmap : MapsTo (U j ∘ F) K (F '' Ω) := fun _ hz => (he'.2 _ hz).1
    have hlands : AnalyticOnNhd ℂ (U j ∘ F) K :=
      he'.1.comp (hF.analytic.mono hk) (fun _ hz => hΩ (hF.maps (hk hz)))
    have hval (z : ℂ) (hz : z ∈ K) :
        conjugated Ω F U j z ∈ Ω ∧ F (conjugated Ω F U j z) = U j (F z) := by
      obtain ⟨u, hu, hu'⟩ := (he'.2 z hz).1
      rw [conjugated, ← hu', (hl.injOn hκ).leftInvOn_invFunOn hu]
      exact ⟨hu, rfl⟩
    exact ⟨hi.comp hlands hmap, fun _ hz => (hval _ hz).1, fun _ hz => (hval _ hz).2⟩
  · have hlm : Tendsto (fun j => 4 * C * ‖T j‖ + C * θ j) atTop (𝓝 0) := by
      simpa using (h.tends.norm.const_mul (4 * C)).add (ht.const_mul C)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hm, hlm.eventually (gt_mem_nhds hε)] with j h' hε' z hz
    rw [dist_comm, dist_eq_norm]
    exact (h'.2 _ hz).2.trans_lt hε'

end AnalyticOverlaps.Field
