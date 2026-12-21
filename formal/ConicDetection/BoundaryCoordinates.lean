import ConicDetection.BoundaryPlane

/-!
# Dichotomy at two full cells

At the lower boundary, every effective pair of matching families has
either a single nonisotropic direction or a split plane, modulo translations.
No secondary matching is substituted in the conclusion.
-/

namespace ConicDetection.Near

open Finset PhaseDetection PhaseDetection.Refinement

variable {I J K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype J] [Fintype I] [DecidableEq K]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {Q : QuadraticForm K V} {r : ℕ} {z w : Tables I V}

theorem boundary_plane (hL : Agreement L r)
    (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 1 < Fintype.card J)
    (hsep : r < Fintype.card J)
    (hm : z ∈ matchingSpace L π τ) (hd : defectForm I Q z ≠ 0)
    (hw : w ∈ matchingSpace L π τ) (hfree : ∀ (t : K) (v : V), w - t • z ≠ flat v) :
    ∃ (c : K) (e : (V × K × K) ≃ₗ[K] matchingSpace L π τ), c ≠ 0 ∧
      (∀ uv, defect Q (e uv).val.1 (e uv).val.2 = c * uv.2.1 * uv.2.2) ∧
      ∀ v i, (e (v,0,0)).val.1 i = v ∧ (e (v,0,0)).val.2 i = v := by
  classical
  have hi : Nonempty I := by
    by_contra! h
    exact hd (by simp [defectForm_apply, defect])
  obtain ⟨j⟩ := hi
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (two_full hL hn ht hm hd j)
  obtain ⟨α,hα⟩ := gap_line hL hsep ha hm (gap_nonzero hL hn hm hd a j) hw
  obtain ⟨β,hβ⟩ := gap_line hL hsep hb hm (gap_nonzero hL hn hm hd b j) hw
  let S := matchingSpace L π τ
  let x := w - β • z
  let y := w - α • z
  have hx : x ∈ S := S.sub_mem hw (S.smul_mem β hm)
  have hy : y ∈ S := S.sub_mem hw (S.smul_mem α hm)
  have hbx : gap (K := K) b j x = 0 := by simp [x,hβ]
  have hay : gap (K := K) a j y = 0 := by simp [y,hα]
  have hax : gap (K := K) a j x ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := two_zero hL hn hsep hm hd hx hab h hbx
    exact hfree β v hv
  have hby : gap (K := K) b j y ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := two_zero hL hn hsep hm hd hy hab hay h
    exact hfree α v hv
  have hx0 : defectForm I Q x = 0 := by
    by_contra ne
    exact gap_nonzero hL hn hx ne b j hbx
  have hy0 : defectForm I Q y = 0 := by
    by_contra ne
    exact gap_nonzero hL hn hy ne a j hay
  have hs := plane_surjective hL hn hsep hm hd ha hb hab hx hy hax hbx hay hby
  have hin := plane_injective hx hy hax hbx hay hby
  obtain ⟨c,hc,he⟩ := plane_form hL hsep hm hd hx hy hx0 hy0 hs
  refine ⟨c, LinearEquiv.ofBijective _ ⟨hin,hs⟩, hc, ?_, ?_⟩
  · intro uv
    rw [← defectForm_apply Q]
    exact he uv
  · intro v i
    change (flat v + ((0 : K) • x + (0 : K) • y)).1 i = v ∧
      (flat v + ((0 : K) • x + (0 : K) • y)).2 i = v
    simp [flat]

end ConicDetection.Near
