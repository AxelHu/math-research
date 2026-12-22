import CutOverlaps.HistoryFlow

/-! Localized version of the compression argument of PlaneFree and
PlaneScale. Global availability of complex quadratics is replaced by
tracking inside just one Euclidean disk. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} {Ω D L J K : Set ℂ} {φ : ι → ℂ → ℂ} {p : ℂ} {F H : ℂ → ℂ}
    {R a : ℝ}

theorem Surface.compose (ctx : Surface Ω φ D L) (hh : Reach Ω φ D L K H) (hf : Reach Ω φ D L J F)
    (hc : IsCompact K) (hm : MapsTo F J K) :
    Reach Ω φ D L J (H ∘ F) := by
  intro ε hε
  obtain ⟨v, hv, hkv, hev⟩ := hh (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hu⟩ := hv.input_margin ctx.inner ctx.guard hc hkv (half_pos hε)
  obtain ⟨w, hw, hkw, hew⟩ := hf (min r ε) (lt_min hr hε)
  have hg (x : ℂ) (hx : x ∈ J) := hu _ (hm hx) _ ((hew x hx).trans_le (min_le_left _ _))
  refine ⟨w ++ v, (hw.mono (min_le_right _ _)).append (hv.mono (half_le_self hε.le)),
    fun x hx => (hkw x hx).append (hg x hx).1, ?_⟩
  intro x hx
  rw [run_concat, Function.comp_apply, Function.comp_apply]
  exact (dist_triangle _ (run v (F x)) _).trans_lt
    ((add_lt_add (hg x hx).2 (hev _ (hm hx))).trans_eq (add_halves _))

structure Arena (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L : Set ℂ) (p : ℂ) (R : ℝ) : Prop
    extends Surface Ω φ D L where
  pos : 0 < R
  holder : closedBall p R ⊆ D
  flow : ∀ {a b c : ℂ} {T : ℝ} {J K : Set ℂ} {X : ℝ → ℂ → ℂ},
    K ⊆ closedBall p R → Paths (quadratic a b c) J K T X → Reach Ω φ D L J (X T)

namespace Arena
variable (cell : Arena Ω φ D L p R)
include cell

theorem compress (h : FreeMotion J F) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Reach Ω φ D L (zoom p a '' J) (zoom p a ∘ F ∘ zoom p a⁻¹) := by
  induction h with
  | @identity J hc =>
    filter_upwards [zoom_small isOpen_ball (show p ∈ ball p R from mem_ball_self cell.pos) hc, self_mem_nhdsWithin] with a hs ha
    apply (Reach.identity ((hs.trans ball_subset_closedBall).trans cell.holder)).congr
    intro z _
    exact (zoom_right p ha z).symm
  | path hc hpath =>
    filter_upwards [zoom_small isOpen_ball (show p ∈ ball p R from mem_ball_self cell.pos) hc, self_mem_nhdsWithin] with a hs ha
    obtain ⟨a', b', c', hh⟩ := zoom_paths hpath p ha
    exact cell.flow (hs.trans ball_subset_closedBall) hh
  | congr _ he ih =>
    filter_upwards [ih, self_mem_nhdsWithin] with a ha ha'
    apply ha.congr
    rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, zoom_left p ha', he hx]
  | @comp J K F H _ _ hc hm hh hf =>
    filter_upwards [hh, hf, self_mem_nhdsWithin] with a hh' hf' ha
    have hm' : MapsTo (zoom p a ∘ F ∘ zoom p a⁻¹) (zoom p a '' J) (zoom p a '' K) := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [Function.comp_apply, zoom_left p ha]
      exact mem_image_of_mem _ (hm hx)
    apply (cell.toSurface.compose hh' hf' (hc.image (zoom_continuous p a)) hm').congr
    intro z _
    simp only [Function.comp_apply, zoom_left p ha]

theorem radial_reach (ha : 0 < a)
    (h₀ : J ⊆ closedBall p R) (h₁ : MapsTo (zoom p a) J (closedBall p R)) :
    Reach Ω φ D L J (zoom p a) := by
  simpa only [radial_end p ha] using
    cell.flow (Subset.refl _) (radial_path ha h₀ h₁)

theorem realize (hf : FreeMotion J F) (hc : IsCompact J)
    (hu : ContinuousOn F J) (h₀ : J ⊆ closedBall p R) (h₁ : MapsTo F J (closedBall p R)) :
    Reach Ω φ D L J F := by
  obtain ⟨a, hm, ha, hb⟩ := ((cell.compress hf).and
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 from Ioo_mem_nhdsGT one_pos)).exists
  have hmap : MapsTo (zoom p a) (closedBall p R) (closedBall p R) := by
    intro x hx
    rw [mem_closedBall, zoom_norm p ha.le]
    exact (mul_le_of_le_one_left dist_nonneg hb.le).trans (mem_closedBall.mp hx)
  have hfirst := cell.radial_reach ha h₀ (hmap.mono h₀ (Subset.refl _))
  have hmid : Reach Ω φ D L J (zoom p a ∘ F) := by
    apply (cell.toSurface.compose hm hfirst (hc.image (zoom_continuous p a)) (mapsTo_image _ _)).congr
    intro z _
    simp only [Function.comp_apply, zoom_left p ha]
  have hlast : Reach Ω φ D L ((zoom p a ∘ F) '' J) (zoom p a⁻¹) := by
    refine cell.radial_reach (inv_pos.mpr ha) (image_subset_iff.mpr ?_) ?_
    · exact fun _ hx => hmap (h₁ hx)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, zoom_left p ha]
      exact h₁ hx
  have hk := hc.image_of_continuousOn ((zoom_continuous p a).comp_continuousOn hu)
  apply (cell.toSurface.compose hlast hmid hk (mapsTo_image _ _)).congr
  intro z _
  exact zoom_left p ha (F z)

end Arena
end CutOverlaps.History
