import HolomorphicOverlaps.PlaneTracksDisk

/-!
# Separated finite subsets, including a point added from another disk
-/

noncomputable section
namespace HolomorphicOverlaps
open Finset Set
open scoped Classical

def Cloud (P : ℂ → Prop) (n : ℕ) (s : ℝ) : Prop :=
  ∃ Z : Finset ℂ, Z.card = n ∧ (∀ z ∈ Z, P z) ∧
    ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → s ≤ ‖x - y‖

namespace Cloud

variable {P Q : ℂ → Prop} {s t c : ℝ} {n : ℕ} {G : ℂ → ℂ}

theorem single {x : ℂ} (hx : P x) (s : ℝ) : Cloud P 1 s := by
  refine ⟨{x}, card_singleton _, ?_, ?_⟩
  · simpa using hx
  · intro y hy z hz hne
    exact (hne ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim

lemma smaller (h : Cloud P n s) (hs : t ≤ s) : Cloud P n t := by
  obtain ⟨Z, hz, hp, hd⟩ := h
  exact ⟨Z, hz, hp, fun x hx y hy hn => hs.trans (hd x hx y hy hn)⟩

theorem map (h : Cloud P n s) (G : ℂ → ℂ) (hc : 0 < c)
    (hm : ∀ z, P z → Q (G z))
    (hl : ∀ x, P x → ∀ y, P y → c * ‖x - y‖ ≤ ‖G x - G y‖) :
    Cloud Q n (c * s) := by
  obtain ⟨Z, hz, hp, hd⟩ := h
  have hi : Set.InjOn G (↑Z : Set ℂ) := by
    intro x hx y hy he
    have hh := hl x (hp x hx) y (hp y hy)
    rw [he, sub_self, norm_zero] at hh
    by_contra hne
    exact (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge hh
  refine ⟨Z.image G, (card_image_iff.mpr hi).trans hz, ?_, ?_⟩
  · intro z h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact hm x (hp x hx)
  · intro z h w hw hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hn : x ≠ y := fun hxy => hne (congrArg G hxy)
    exact (mul_le_mul_of_nonneg_left (hd x hx y hy hn) hc.le).trans
      (hl x (hp x hx) y (hp y hy))

theorem adjoin (h : Cloud P n s) (hs : 0 < s) {x : ℂ} (hx : Q x)
    (hm : ∀ z, P z → Q z) (hl : ∀ y, P y → s ≤ ‖x - y‖) :
    Cloud Q (n+1) s := by
  obtain ⟨Z, hz, hp, hd⟩ := h
  have hn : x ∉ Z := by
    intro hx'
    have hh := hl x (hp x hx')
    exact hs.not_ge (by simpa using hh)
  refine ⟨insert x Z, by rw [card_insert_of_notMem hn, hz], ?_, ?_⟩
  · intro z h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hx
    · exact hm z (hp z h)
  · intro u hu v hv hn'
    rcases Finset.mem_insert.mp hu with hu' | hu'
    · subst u
      rcases Finset.mem_insert.mp hv with hv' | hv'
      · exact (hn' hv'.symm).elim
      · exact hl v (hp v hv')
    · rcases Finset.mem_insert.mp hv with hv' | hv'
      · subst v
        rw [norm_sub_rev]
        exact hl u (hp u hu')
      · exact hd u hu' v hv' hn'

end Cloud
end HolomorphicOverlaps
