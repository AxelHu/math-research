import HolomorphicOverlaps.PlaneFractional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Removing a closed disk strictly inside an open connected set

A separating cover of the complement would put an entire nearby circle
on one side. Fill that circle on the same side, choosing its radius so
that both original witnesses remain outside.
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric

variable {S U V : Set ℂ} {c : ℂ} {r R : ℝ}

private lemma fill_circle (hs : IsPreconnected S) (hu : IsOpen U) (hv : IsOpen V)
    (hc : S \ closedBall c r ⊆ U ∪ V) (hr : r < R) (ht : sphere c R ⊆ U)
    (hx : (S ∩ U).Nonempty) (hy : (S ∩ (V ∩ (closedBall c R)ᶜ)).Nonempty) :
    ((S \ closedBall c r) ∩ (U ∩ V)).Nonempty := by
  have hcover : S ⊆ (U ∪ ball c R) ∪ (V ∩ (closedBall c R)ᶜ) := by
    intro z hz
    rcases lt_trichotomy (dist z c) R with h | h | h
    · exact Or.inl (Or.inr (mem_ball.mpr h))
    · exact Or.inl (Or.inl (ht (mem_sphere.mpr h)))
    have hmem : z ∉ closedBall c R := fun hw => h.not_ge (mem_closedBall.mp hw)
    rcases hc ⟨hz, fun hw => hmem (closedBall_subset_closedBall hr.le hw)⟩ with h₁ | h₂
    · exact Or.inl (Or.inl h₁)
    exact Or.inr ⟨h₂, hmem⟩
  obtain ⟨x, hxs, hxu⟩ := hx
  obtain ⟨z, hz, h₁, h₂, h₃⟩ := hs _ _ (hu.union isOpen_ball)
    (hv.inter isClosed_closedBall.isOpen_compl) hcover ⟨x, hxs, Or.inl hxu⟩ hy
  exact ⟨z, ⟨hz, fun hw => h₃ (closedBall_subset_closedBall hr.le hw)⟩,
    h₁.resolve_right (fun hw => h₃ (ball_subset_closedBall hw)), h₂⟩

theorem remove_closed_disk (hs : IsPreconnected S) (ho : IsOpen S)
    (hr : 0 ≤ r) (hk : closedBall c r ⊆ S) : IsPreconnected (S \ closedBall c r) := by
  intro U V hu hv hc hx hy
  obtain ⟨x, ⟨hxs, hxr⟩, hxu⟩ := hx
  obtain ⟨y, ⟨hys, hyr⟩, hyv⟩ := hy
  obtain ⟨d, hd, hd'⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open ho hk
  rw [cthickening_closedBall hd.le hr] at hd'
  obtain ⟨R, hR, hR'⟩ := exists_between
    (lt_min (lt_add_of_pos_left r hd)
      (lt_min (lt_of_not_ge (mt mem_closedBall.mpr hxr)) (lt_of_not_ge (mt mem_closedBall.mpr hyr))))
  have hk' : sphere c R ⊆ S \ closedBall c r := by
    intro z hz
    have he := mem_sphere.mp hz
    exact ⟨hd' (mem_closedBall.mpr (he.trans_le (lt_min_iff.mp hR').1.le)),
      fun h => hR.not_ge (he ▸ mem_closedBall.mp h)⟩
  have hx' : x ∈ (closedBall c R)ᶜ :=
    fun h => (lt_min_iff.mp (lt_min_iff.mp hR').2).1.not_ge (mem_closedBall.mp h)
  have hy' : y ∈ (closedBall c R)ᶜ :=
    fun h => (lt_min_iff.mp (lt_min_iff.mp hR').2).2.not_ge (mem_closedBall.mp h)
  by_cases hU : sphere c R ⊆ U
  · exact fill_circle hs hu hv hc hR hU ⟨x, hxs, hxu⟩ ⟨y, hys, hyv, hy'⟩
  by_cases hV : sphere c R ⊆ V
  · rw [inter_comm U V]
    exact fill_circle hs hv hu (by rwa [union_comm]) hR hV ⟨y, hys, hyv⟩ ⟨x, hxs, hxu, hx'⟩
  obtain ⟨z, hz, hn⟩ := not_subset.mp hU
  obtain ⟨w, hw, hn'⟩ := not_subset.mp hV
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hconn := (isConnected_sphere hdim c (hr.trans hR.le)).isPreconnected
  obtain ⟨v, hv', h₁, h₂⟩ := hconn U V hu hv (hk'.trans hc)
    ⟨w, hw, (hc (hk' hw)).resolve_right hn'⟩ ⟨z, hz, (hc (hk' hz)).resolve_left hn⟩
  exact ⟨v, hk' hv', h₁, h₂⟩

end HolomorphicOverlaps
