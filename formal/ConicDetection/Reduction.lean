import ConicDetection.CrossRatio
import ConicDetection.Orbit

/-!
# Reduction to five layouts

The finite orbit theorem and the geometric classification combine to
give a criterion for arbitrary eight-site tests.
-/

namespace ConicDetection

open PhaseDetection.Refinement

variable {F I J J' : Type*} [Field F] [Fintype F] [Fintype I] {ψ : AddChar F ℂ}
variable {p : J → Option F} {π τ : J → Equiv.Perm I}

theorem effective_reindex (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (σ : J' ≃ J) :
    Effective (p ∘ σ) (π ∘ σ) (τ ∘ σ) ψ ↔ Effective p π τ ψ := by
  rw [effective_iff hF hψ, effective_iff hF hψ]
  constructor
  · rintro ⟨X,Y,hm,hd⟩
    refine ⟨X,Y,?_,hd⟩
    intro j
    obtain ⟨t,rfl⟩ := σ.surjective j
    exact hm t
  · rintro ⟨X,Y,hm,hd⟩
    exact ⟨X,Y,fun j => hm (σ j),hd⟩

theorem effective_relabel (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (h : Effective p π π ψ) (a b : Equiv.Perm I) :
    Effective p (relabel π a b) (relabel π a b) ψ := by
  obtain ⟨X,Y,hm,hd⟩ := (effective_iff hF hψ).mp h
  refine (effective_iff hF hψ).mpr ⟨X ∘ b.symm,Y ∘ a,?_,?_⟩
  · intro j i
    simpa [relabel] using hm j (a i)
  · simpa only [defect, Function.comp_apply, Equiv.sum_comp b.symm (fun i => phase F (X i)),
      Equiv.sum_comp a (fun i => phase F (Y i))] using hd

theorem effective_inverse (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (h : Effective p π π ψ) : Effective p (fun j => (π j).symm) (fun j => (π j).symm) ψ := by
  obtain ⟨X,Y,hm,hd⟩ := (effective_iff hF hψ).mp h
  refine (effective_iff hF hψ).mpr ⟨Y,X,?_,sub_ne_zero.mpr (sub_ne_zero.mp hd).symm⟩
  intro j i
  have he := (hm j ((π j).symm i)).1.symm
  rw [Equiv.apply_symm_apply] at he
  exact ⟨he,he⟩

namespace Four

variable [DecidableEq F] {sites : Fin 8 → Option F}

/-- Each successful ordering gives an explicit wiring on the original sites. -/
theorem from_order (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hp : Function.Injective sites) (l : Layout) (σ : Equiv.Perm (Fin 8))
    (hc : Chart l (cross (sites ∘ σ))) :
    Effective sites (wire l ∘ σ.symm) (wire l ∘ σ.symm) ψ := by
  have h := (cross_ratio_iff l hF hψ (hp.comp σ.injective)).mpr hc
  apply (effective_reindex hF hψ σ).mp
  simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using h

/-- All twin permutations on the left, only site orders and chart equations
on the right. -/
theorem eight_site_criterion (hF : ringChar F ≠ 2)
    (hψ : ψ.IsPrimitive) (hp : Function.Injective sites) :
    (∃ π τ : Fin 8 → Equiv.Perm (Fin 4), Effective sites π τ ψ) ↔
    ∃ (l : Layout) (σ : Equiv.Perm (Fin 8)), Chart l (cross (sites ∘ σ)) := by
  constructor
  · rintro ⟨π, τ, he⟩
    obtain ⟨hτ,hinj,hh⟩ := conic_layout hp (Ring.two_ne_zero hF) (by decide) (by decide) he
    subst τ
    obtain ⟨l,σ,a,b,h⟩ := Orbit.complete π hinj hh
    refine ⟨l, σ, (cross_ratio_iff l hF hψ (hp.comp σ.injective)).mp ?_⟩
    have hσ := (effective_reindex hF hψ σ).mpr he
    rcases h with h | h
    · rw [h]
      exact effective_relabel hF hψ hσ a b
    · rw [h]
      exact effective_relabel hF hψ (effective_inverse hF hψ hσ) a b
  · rintro ⟨l,σ,hc⟩
    exact ⟨_,_,from_order hF hψ hp l σ hc⟩

end Four

end ConicDetection
