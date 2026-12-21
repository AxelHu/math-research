import PhaseDetection.Refinement
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension and minimality of the refined space

The linear parametrization in the parent module also covers infinite
ambient dimensions. Here we record its geometric consequences.
-/

namespace PhaseDetection.Refinement

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {L : J → V →ₗ[K] K} {π ρ : J → Equiv.Perm I}

private theorem split_parameter (e : (V × K) ≃ₗ[K] matchingSpace L π ρ) (w : V) (t : K) :
    (e (w,t)).val = (e (w,0)).val + t • (e (0,1)).val := by
  change (e (w,t)).val = (e (w,0) + t • e (0,1)).val
  rw [← map_smul, ← map_add]
  simp

/-- The translation slice and any one non-translation point generate
the entire parametrized subspace. -/
private theorem recovers_space (e : (V × K) ≃ₗ[K] matchingSpace L π ρ)
    (S : Submodule K (Tables I V)) (translations : ∀ w, (e (w,0)).val ∈ S)
    (w : V) (t : K) (ht : t ≠ 0) (h : (e (w,t)).val ∈ S) :
    matchingSpace L π ρ ≤ S := by
  have hv : (e (0,1)).val ∈ S := by
    rw [split_parameter] at h
    have hsub := S.sub_mem h (translations w)
    rw [add_sub_cancel_left] at hsub
    simpa only [inv_smul_smul₀ ht] using S.smul_mem t⁻¹ hsub
  intro z hz
  obtain ⟨⟨u,s⟩, hrep⟩ := e.surjective ⟨z,hz⟩
  have he : (e (u,s)).val = z := congrArg Subtype.val hrep
  rw [← he, split_parameter]
  exact S.add_mem (translations u) (S.smul_mem s hv)

private theorem one_direction (e : (V × K) ≃ₗ[K] matchingSpace L π ρ)
    (ht : ∀ w i, (e (w,0)).val.1 i = w ∧ (e (w,0)).val.2 i = w)
    (j : J) (a b : I) :
    ∃ r s : K, ∀ z : matchingSpace L π ρ,
      L j (z.val.1 a - z.val.1 b) = (e.symm z).2 * r ∧
      L j (z.val.2 a - z.val.2 b) = (e.symm z).2 * s := by
  let z₁ := (e (0,1)).val
  refine ⟨L j (z₁.1 a - z₁.1 b), L j (z₁.2 a - z₁.2 b), ?_⟩
  intro z
  obtain ⟨⟨w,t⟩, rfl⟩ := e.surjective z
  rw [e.symm_apply_apply, split_parameter]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, (ht w a).1, (ht w b).1, (ht w a).2, (ht w b).2,
    add_sub_add_left_eq_sub, ← smul_sub, map_smul, smul_eq_mul]
  exact ⟨rfl, rfl⟩

/-- The refined space has one dimension beyond translations. All column
differences factor through the same surjective functional. No proper
matching subspace can retain a nonzero defect. -/
theorem rank_one_geometry [Fintype I] [Fintype J] [Module.Finite K V]
    (L : J → V →ₗ[K] K) (Q : QuadraticForm K V) (π τ : J → Equiv.Perm I)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (ρ : J → Equiv.Perm I) (c : K) (t : matchingSpace L π ρ →ₗ[K] K),
      matchingSpace L π ρ ≤ matchingSpace L π τ ∧
      Module.finrank K (matchingSpace L π ρ) = Module.finrank K V + 1 ∧
      c ≠ 0 ∧ Function.Surjective t ∧
      (∀ z : matchingSpace L π ρ, defect Q z.val.1 z.val.2 = c * (t z)^2) ∧
      (∀ j a b, ∃ r s : K, ∀ z : matchingSpace L π ρ,
        L j (z.val.1 a - z.val.1 b) = t z * r ∧ L j (z.val.2 a - z.val.2 b) = t z * s) ∧
      ∀ σ υ : J → Equiv.Perm I, matchingSpace L σ υ ≤ matchingSpace L π ρ →
        (∃ X Y, Match L σ υ X Y ∧ defect Q X Y ≠ 0) →
        matchingSpace L σ υ = matchingSpace L π ρ := by
  obtain ⟨ρ, c, e, hc, old, hq, ht⟩ := rank_one_linear L Q π τ hinj hsep hdet
  let t := (LinearMap.snd K V K).comp e.symm.toLinearMap
  have st (wt : V × K) : t (e wt) = wt.2 := by simp [t]
  refine ⟨ρ, c, t, fun _ h => old _ _ h, ?_, hc, fun u => ⟨e (0,u), st _⟩,
    ?_, one_direction e ht, ?_⟩
  · rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · intro z
    obtain ⟨wt, rfl⟩ := e.surjective z
    rw [st, hq]
  · rintro σ υ sub ⟨X,Y,hm,hne⟩
    have hxy : (X,Y) ∈ matchingSpace L σ υ := hm
    obtain ⟨⟨u,s⟩, hrep⟩ := e.surjective ⟨(X,Y), sub hxy⟩
    have he : (e (u,s)).val = (X,Y) := congrArg Subtype.val hrep
    have hs : s ≠ 0 := by
      intro h
      have val := hq (u,s)
      rw [he] at val
      exact hne (by simpa [h] using val)
    refine le_antisymm sub (recovers_space e _ ?_ u s hs (he.symm ▸ hxy))
    intro w
    change Match L σ υ (e (w,0)).val.1 (e (w,0)).val.2
    intro j i
    rw [(ht w i).2, (ht w (σ j i)).1, (ht w (υ j i)).1]
    exact ⟨rfl, rfl⟩

end PhaseDetection.Refinement
