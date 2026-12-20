import HolomorphicOverlaps.PlaneFree

/-!
# Radial compression and decompression by autonomous linear velocities
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω D L J : Set ℂ} {φ : ι → ℂ → ℂ} {p : ℂ}
  {a R : ℝ} {F : ℂ → ℂ}

def radial (p : ℂ) (a t : ℝ) := zoom p (Real.exp (t * Real.log a))

lemma radial_end (p : ℂ) (ha : 0 < a) : radial p a 1 = zoom p a := by
  simp [radial, Real.exp_log ha]

lemma radial_path (ha : 0 < a) (h₀ : J ⊆ closedBall p R)
    (h₁ : MapsTo (zoom p a) J (closedBall p R)) :
    Paths (quadratic (-(Real.log a : ℂ) * p) (Real.log a) 0)
      J (closedBall p R) 1 (radial p a) := by
  refine ⟨one_pos, ?_, ?_, ?_⟩
  · intro x _
    simp [radial, zoom]
  · intro x hx t ht
    rw [radial, mem_closedBall, zoom_norm p (Real.exp_pos _).le]
    rcases le_total a 1 with ha' | ha'
    · have h := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ht.1 (Real.log_nonpos ha.le ha'))
      exact (mul_le_of_le_one_left dist_nonneg h).trans (mem_closedBall.mp (h₀ hx))
    have h : Real.exp (t * Real.log a) ≤ a :=
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left
        (Real.log_nonneg ha') ht.2)).trans_eq (Real.exp_log ha)
    have hz := h₁ hx
    rw [mem_closedBall, zoom_norm p ha.le] at hz
    exact (mul_le_mul_of_nonneg_right h dist_nonneg).trans hz
  intro x _ t _
  have h := ((((hasDerivAt_id' t).mul_const (Real.log a)).exp.ofReal_comp).mul_const
    (x - p)).const_add p
  convert h.hasDerivWithinAt using 1
  unfold quadratic radial zoom
  push_cast
  ring

theorem Stage.zoom (ctx : Stage Ω φ D L) (ha : 0 < a) (hd : closedBall p R ⊆ D)
    (h₀ : J ⊆ closedBall p R) (h₁ : MapsTo (zoom p a) J (closedBall p R)) :
    Reach Ω φ D L J (zoom p a) := by
  simpa only [radial_end p ha] using
    ctx.flow (isCompact_closedBall _ _) hd (radial_path ha h₀ h₁)

theorem FreeMotion.realize (hf : FreeMotion J F) (ctx : Stage Ω φ D L)
    (hp : p ∈ D) (hd : closedBall p R ⊆ D) (hc : IsCompact J)
    (hu : ContinuousOn F J) (h₀ : J ⊆ closedBall p R) (h₁ : MapsTo F J (closedBall p R)) :
    Reach Ω φ D L J F := by
  obtain ⟨a, hm, ha, hb⟩ := ((hf.compress ctx hp).and
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 from Ioo_mem_nhdsGT one_pos)).exists
  have hmap : MapsTo (zoom p a) (closedBall p R) (closedBall p R) := by
    intro x hx
    rw [mem_closedBall, zoom_norm p ha.le]
    exact (mul_le_of_le_one_left dist_nonneg hb.le).trans (mem_closedBall.mp hx)
  have hfirst := ctx.zoom ha hd h₀ (hmap.mono h₀ (Subset.refl _))
  have hmid : Reach Ω φ D L J (zoom p a ∘ F) := by
    apply (hm.comp hfirst ctx (hc.image (zoom_continuous p a)) (mapsTo_image _ _)).congr
    intro z _
    simp only [Function.comp_apply, zoom_left p ha]
  have hlast : Reach Ω φ D L ((zoom p a ∘ F) '' J) (zoom p a⁻¹) := by
    refine ctx.zoom (inv_pos.mpr ha) hd (image_subset_iff.mpr ?_) ?_
    · exact fun _ hx => hmap (h₁ hx)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, zoom_left p ha]
      exact h₁ hx
  have hk := hc.image_of_continuousOn ((zoom_continuous p a).comp_continuousOn hu)
  apply (hlast.comp hmid ctx hk (mapsTo_image _ _)).congr
  intro z _
  exact zoom_left p ha (F z)

end HolomorphicOverlaps
