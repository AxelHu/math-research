import HolomorphicOverlaps.PlaneScale

/-!
# Translation, dilation and a single elementary fractional motion

The fractional motion has time-independent velocity -c w². The only
restriction on its starting set is the nonvanishing of the denominator
along the whole time interval.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {J : Set ℂ} {F : ℂ → ℂ}

lemma FreeMotion.shift (hc : IsCompact J) (b : ℂ) :
    FreeMotion J (fun z => b + z) := by
  let X := fun (t : ℝ) z => (t : ℂ) * b + z
  have ht : FreeMotion J (X 1) := by
    apply FreeMotion.single (a := b) (b := 0) (c := 0) hc one_pos
    · simp [X]
    · unfold X
      fun_prop
    intro x _ t _
    simpa [X, quadratic] using (((hasDerivAt_id' t).ofReal_comp.mul_const b).add_const x)
  exact ht.congr fun _ _ => by simp [X]

lemma FreeMotion.dilate (hc : IsCompact J) {a : ℝ} (ha : 0 < a) :
    FreeMotion J (fun z => (a : ℂ) * z) := by
  obtain ⟨R, hr, hb⟩ := hc.isBounded.exists_pos_norm_le
  have h₀ : J ⊆ closedBall (0 : ℂ) (max R (a * R)) :=
    fun z hz => mem_closedBall_zero_iff.mpr ((hb z hz).trans (le_max_left _ _))
  have h₁ : MapsTo (zoom 0 a) J (closedBall 0 (max R (a * R))) := by
    intro z hz
    rw [mem_closedBall, zoom_norm _ ha.le, dist_zero_right]
    exact (mul_le_mul_of_nonneg_left (hb z hz) ha.le).trans (le_max_right _ _)
  have ht := FreeMotion.path (isCompact_closedBall _ _) (radial_path ha h₀ h₁)
  exact ht.congr fun _ _ => by simp [radial_end 0 ha, zoom]

lemma FreeMotion.fraction (hc : IsCompact J) (c : ℂ)
    (hd : ∀ z ∈ J, ∀ t ∈ Icc (0 : ℝ) 1, 1 + (t : ℂ) * c * z ≠ 0) :
    FreeMotion J (fun z => z / (1 + c * z)) := by
  let X := fun (t : ℝ) (z : ℂ) => z / (1 + (t : ℂ) * c * z)
  have ht : FreeMotion J (X 1) := by
    apply FreeMotion.single (a := 0) (b := 0) (c := -c) hc one_pos
    · simp [X]
    · exact continuousOn_snd.div (by fun_prop) (fun p hp => hd _ hp.2 _ hp.1)
    intro x hx t ht'
    have hden := ((((hasDerivAt_id' t).ofReal_comp.mul_const c).mul_const x).const_add 1)
    have he := (hasDerivAt_const t x).div hden (hd x hx t ht')
    convert he using 1
    unfold quadratic X
    simp only [Complex.ofReal_one, zero_mul, zero_add, one_mul, div_pow, ← mul_div_assoc]
    ring
  exact ht.congr fun _ _ => by simp [X]

lemma FreeMotion.after {H : ℂ → ℂ} (hh : FreeMotion (F '' J) H)
    (hf : FreeMotion J F) (hc : IsCompact J) (hu : ContinuousOn F J) :
    FreeMotion J (H ∘ F) :=
  hh.comp hf (hc.image_of_continuousOn hu) (mapsTo_image _ _)

end HolomorphicOverlaps
