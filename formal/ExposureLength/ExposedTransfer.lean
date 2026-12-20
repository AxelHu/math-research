import ExposureLength.DepthTwo

/-! Lift strict inequalities on the polar to genuine points in
a prescribed supporting face of the original cone. -/

noncomputable section
namespace TangentChains.Depth

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {K : Set E} {R : E → ℝ}
    {F : ι → E →ₗ[ℝ] ℝ} {x : E} {h q : E →ₗ[ℝ] ℝ}

theorem strict_to_face (hc : ConeHyp K) (hd : DominationFor K (Fin 2))
    (hx : x ∈ polar K R) (hh : h ∈ DualFace K R) (hp : 0 < h x)
    (hq : q ∈ DualFace K R) (he : q x = 0)
    (hz : ∀ p ∈ zeros K R, ∀ i, F i p = 0) (hf : ∀ i, F i x < 0) :
    ∃ p ∈ K, q p = 0 ∧ ∀ i, F i p < 0 := by
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := multiplier (on_kernel hc q) F fun p hpk => hn p hpk.1 hpk.2
  have hv (p : E) (hpk : p ∈ K) (he' : q p = 0) : 0 ≤ average F a p := by
    rw [average_eval]
    exact ha' _ ⟨hpk,he'⟩
  exact (average_negative ha hf).not_ge (sign_on_face hc hd hx hh hp hq he
    (average_vanish a hz) hv)

theorem transfer_exposed (hc : ConeHyp K) (hd : DominationFor K (Fin 2))
    (hx : x ∈ polar K R) (hh : h ∈ DualFace K R) (hp : 0 < h x)
    (hq : q ∈ DualFace K R) (he : q x = 0)
    (hz : ∀ p ∈ zeros K R, ∀ i, F i p = 0) (hf : ∀ i, F i x < 0) :
    ∃ p ∈ K, 0 < h p ∧ q p = 0 ∧ ∀ i, F i p < 0 := by
  let G := adjoin (-h) F
  have hg (p : E) (h0 : p ∈ zeros K R) (i : Option ι) : G i p = 0 := by
    cases i with
    | none => exact neg_eq_zero.mpr ((hh _ h0.1).2 h0.2)
    | some j => exact hz p h0 j
  have hn (i : Option ι) : G i x < 0 := by
    cases i with
    | none => exact neg_neg_of_pos hp
    | some j => exact hf j
  obtain ⟨p,hpk,hz',hv⟩ := strict_to_face hc hd hx hh hp hq he hg hn
  exact ⟨p,hpk,neg_neg_iff_pos.mp (hv none),hz',fun i => hv (some i)⟩

end TangentChains.Depth
