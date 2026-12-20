import HolomorphicOverlaps.PlaneElementary

/-!
# Moving a pole over a connected component of the complement

Use the coordinate Wₓ(z) = 1/(x-z). For a segment from x to y,
Wᵧ is obtained from Wₓ by one autonomous fractional motion.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

def reciprocalAt (x z : ℂ) := 1 / (x - z)

variable {J : Set ℂ} {x y : ℂ} {R : ℝ}

lemma pole_ne (hx : x ∉ J) (z : ℂ) (hz : z ∈ J) : x - z ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h.symm ▸ hz)

lemma pole_continuous (hx : x ∉ J) : ContinuousOn (reciprocalAt x) J :=
  continuousOn_const.div (by fun_prop) (pole_ne hx)

lemma slide_pole (hc : IsCompact J) (hx : x ∉ J) (hy : y ∉ J)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∉ J)
    (hf : FreeMotion J (reciprocalAt x)) : FreeMotion J (reciprocalAt y) := by
  have hu := pole_continuous hx
  have hd : ∀ w ∈ reciprocalAt x '' J, ∀ t ∈ Icc (0 : ℝ) 1,
      1 + (t : ℂ) * (y - x) * w ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩ t ht
    have h₁ := pole_ne hx z hz
    have h₂ := pole_ne (hs t ht) z hz
    rw [Complex.real_smul] at h₂
    have he : 1 + (t : ℂ) * (y - x) * reciprocalAt x z =
        (x + (t : ℂ) * (y - x) - z) / (x - z) := by
      unfold reciprocalAt
      field_simp
      ring
    rw [he]
    exact div_ne_zero h₂ h₁
  apply ((FreeMotion.fraction (hc.image_of_continuousOn hu) _ hd).after hf hc hu).congr
  intro z hz
  have h₁ := pole_ne hx z hz
  have h₂ := pole_ne hy z hz
  rw [Function.comp_apply, reciprocalAt, reciprocalAt]
  have he : 1 + (y - x) * (1 / (x - z)) = (y - z) / (x - z) := by
    field_simp
    ring
  rw [he, div_div_div_cancel_right₀ h₁]

theorem move_pole (hc : IsCompact J) (hs : IsPreconnected Jᶜ)
    (hx : x ∉ J) (hy : y ∉ J) (hf : FreeMotion J (reciprocalAt x)) :
    FreeMotion J (reciprocalAt y) := by
  let M := fun z => FreeMotion J (reciprocalAt z)
  have hloc (z : ℂ) (hz : z ∈ Jᶜ) : ∀ᶠ w in 𝓝[Jᶜ] z, M z ↔ M w := by
    obtain ⟨r, hr, hk⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hz)
    have hz' := mem_ball_self (x := z) hr
    have hv := convex_ball z r
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)] with w hw
    exact ⟨slide_pole hc hz (hk hw) (fun _ ht => hk (hv.add_smul_sub_mem hz' hw ht)),
      slide_pole hc (hk hw) hz (fun _ ht => hk (hv.add_smul_sub_mem hw hz' ht))⟩
  exact (hs.induction₂ (fun u v => M u ↔ M v) hloc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp hf

end HolomorphicOverlaps
