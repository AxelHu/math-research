import TangentChains.Gauge
import Mathlib.Analysis.LocallyConvex.Separation

/-! A closed pointed cone admits finitely many separating positive
forms, and one nonnegative form majorizing the ambient norm on it. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

structure ConeHyp (K : Set E) : Prop where
  zero : (0 : E) ∈ K
  add : ∀ ⦃p q : E⦄, p ∈ K → q ∈ K → p + q ∈ K
  scale : ∀ ⦃s : ℝ⦄ ⦃p : E⦄, 0 ≤ s → p ∈ K → s • p ∈ K
  closed : IsClosed K
  pointed : ∀ ⦃p : E⦄, p ∈ K → -p ∈ K → p = 0

def DualPos (K : Set E) : Set (E →ₗ[ℝ] ℝ) := {f | ∀ p ∈ K, 0 ≤ f p}

theorem ConeHyp.separate (hc : ConeHyp K) {x : E} (hx : x ∉ K) :
    ∃ f ∈ DualPos K, f x < 0 := by
  have hv : Convex ℝ K := fun _ hp _ hq _ _ hs ht _ => hc.add (hc.scale hs hp) (hc.scale ht hq)
  obtain ⟨f,u,hx,hu⟩ := geometric_hahn_banach_point_closed hv hc.closed hx
  have hz : u < 0 := by simpa using hu 0 hc.zero
  refine ⟨f.toLinearMap,?_,hx.trans hz⟩
  intro p hp
  change 0 ≤ f p
  by_contra! hn
  have h := hu _ (hc.scale (div_nonneg_of_nonpos hz.le hn.le) hp)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at h
  exact h.false

theorem ConeHyp.dual_sep (hc : ConeHyp K) {x : E}
    (hh : ∀ f ∈ DualPos K, f x = 0) : x = 0 := by
  apply hc.pointed
  · by_contra h
    obtain ⟨f,hf,hn⟩ := hc.separate h
    exact hn.ne (hh f hf)
  by_contra h
  obtain ⟨f,hf,hn⟩ := hc.separate h
  rw [map_neg,hh f hf,neg_zero] at hn
  exact hn.false

variable [FiniteDimensional ℝ E]

theorem ConeHyp.separating_family (hc : ConeHyp K) :
    ∃ (U : Finset (E →ₗ[ℝ] ℝ)) (h : E →ₗ[ℝ] ℝ), (U : Set _) ⊆ DualPos K ∧
      (∀ p q, (∀ f ∈ U, f p = f q) → p = q) ∧ ∀ p ∈ K, ‖p‖ ≤ h p := by
  obtain ⟨U,h,hu,he,_,hv⟩ := finite_gauge (N := DualPos K) (K := K) (fun _ hf => hf)
  refine ⟨U,h,hu,?_,?_⟩
  · intro p q hpq
    apply sub_eq_zero.mp
    apply hc.dual_sep
    exact he _ (fun f hf => by rw [map_sub,hpq f hf,sub_self])
  intro p hp
  obtain ⟨q,hq,heq⟩ := hv p hp
  have hqp : q = p := sub_eq_zero.mp (hc.dual_sep
    (fun f hf => by rw [map_sub,heq f hf,sub_self]))
  exact hqp ▸ hq

end TangentChains
