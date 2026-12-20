import ExposureLength.TangentObstruction

/-! A single maximum can witness failure for every strict
normal at the same marked point. Its contact dual cone is exactly
the prescribed one. -/

noncomputable section
namespace TangentChains.Length

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {p x : E} {m : ℕ}
    {h : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}

def Anchored (K : Set E) (p : E) (m : ℕ) : Prop :=
  ∃ (F : Fin m → E →ₗ[ℝ] ℝ) (R : E → ℝ), MaximumOn K F R ∧
    (∀ k ∈ K, 0 ≤ R k) ∧ p ∈ zeros K R ∧ DualPos (tangent K p) = DualFace K R ∧
    ∃ h ∈ DualFace K R, UnboundedRatio K R h

def Simultaneous (K : Set E) (p : E) (m : ℕ) : Prop :=
  ∃ (F : Fin m → E →ₗ[ℝ] ℝ) (R : E → ℝ), MaximumOn K F R ∧
    (∀ k ∈ K, 0 ≤ R k) ∧ p ∈ zeros K R ∧ DualPos (tangent K p) = DualFace K R ∧
    (∀ i, F i p = 0) ∧ ∃ x ∈ tangent K p, x ∉ axis (tangent K p) ∧
      (∀ i, F i x ≤ 0) ∧ ∀ h ∈ DualPos (tangent K p), 0 < h x → UnboundedRatio K R h

theorem Anchored.failure (h : Anchored K p m) : ¬DominationFor K (Fin m) := by
  obtain ⟨F,R,hm,hr,_,_,v,hv,hu⟩ := h
  exact hu.not_domination hm hr hv (Fintype.card_fin m).le

variable [FiniteDimensional ℝ E]

theorem Simultaneous.anchored (hc : ConeHyp K) (h : Simultaneous K p m) : Anchored K p m := by
  obtain ⟨F,R,hm,hr,hp,he,_,x,hx,ho,_,hu⟩ := h
  obtain ⟨v,hv,hdet⟩ := strict_axis_form (tangent_region hc p) isClosed_closure
  have hv' : 0 < v x :=
    lt_of_le_of_ne (hv _ hx) (fun hz => ho ((hdet x hx).mp hz.symm))
  exact ⟨F,R,hm,hr,hp,he,v,he.le hv,hu v hv hv'⟩

theorem simultaneous_of_forms [Fintype ι] [Nonempty ι] (hc : ConeHyp K) (hpk : p ∈ K)
    (hx : x ∈ tangent K p) (hh : h ∈ DualPos (tangent K p)) (hp : 0 < h x)
    (hdet : ∀ k ∈ tangent K p, h k = 0 ↔ k ∈ axis (tangent K p))
    (hf : ∀ i, F i p = 0) (he : ∀ i, F i x ≤ 0) (hb : ∀ k ∈ K, ∃ i, 0 ≤ F i k)
    (hcover : PositiveCover K F h) (hcard : Fintype.card ι ≤ m) :
    Simultaneous K p m := by
  obtain ⟨R,hm⟩ := maximum_exists K F
  have hr (k : E) (hk : k ∈ K) : 0 ≤ R k := by
    obtain ⟨i,hi⟩ := hb k hk
    exact hi.trans ((hm k hk).1 i)
  have h0 : R p = 0 := by
    obtain ⟨i,hi⟩ := (hm _ hpk).2
    exact hi.symm.trans (hf i)
  have hh' : h ∈ DualPos K := fun _ hk => hh _ (into_tangent p hk)
  have heq : DualPos (tangent K p) = DualFace K R := by
    ext v
    refine ⟨fun hv k hk => ⟨hv _ (into_tangent p hk),fun hz => ?_⟩,
      fun hv => (tangent_dual hc).mpr ⟨fun _ hk => (hv _ hk).1,(hv _ hpk).2 h0⟩⟩
    exact zero_axis hv ((hdet _ (into_tangent p hk)).mp
      (hcover.vanish hh' hk fun i => ((hm k hk).1 i).trans_eq hz))
  have hmn : Fintype.card ι ≤ Fintype.card (Fin m) := by simpa using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hmn
  refine ⟨F ∘ Function.invFun e,R,maximum_surjection hm (Function.invFun_surjective e.injective),
    hr,⟨hpk,h0⟩,heq,fun _ => hf _,x,hx,fun ho => hp.ne' (zero_axis hh ho),fun _ => he _,?_⟩
  exact fun _ hv hv' => tangent_ratio hc hx hv hv' hf he hm

end TangentChains.Length
