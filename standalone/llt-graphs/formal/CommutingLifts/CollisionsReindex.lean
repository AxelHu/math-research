module
public import CommutingLifts.CollisionsMultiplicity

/-!
# Reindexing the symmetric group and transporting multiplicities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Virtual Cumulants.Alternant Module Equiv Finset
open scoped Classical
namespace Types

variable {V W K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] (e : V ≃ W)
  {ρ : Perm V →* Module.End K A} {τ ζ : Perm W →* Module.End K B}

/-- View an action on permuted labels as an action on the source labels. -/
def change (e : V ≃ W) (τ : Perm W →* Module.End K B) :=
  τ.comp e.permCongrHom.toMonoidHom

theorem change_apply (σ : Perm V) : change e τ σ = τ (e.permCongr σ) := rfl

theorem backward {f : B →ₗ[K] A} (h : f ∈ hom (change e τ) ρ) :
    f ∈ hom τ (change e.symm ρ) := by
  intro σ x
  have ht := h (e.permCongr.symm σ) x
  rw [change_apply,Equiv.apply_symm_apply,permCongr_symm] at ht
  exact ht

theorem change_hom {Q : Perm W →* Module.End K A} {f : A →ₗ[K] B} (h : f ∈ hom Q τ) :
    f ∈ hom (change e Q) (change e τ) := fun σ x => h (e.permCongr σ) x

theorem frequencies [Fintype V] [Fintype W] {I : Type*} (w : W → I) :
    freq (w ∘ e) = freq w := funext fun i =>
  Equiv.sum_comp e (fun x => if w x = i then 1 else 0)

theorem change_score [Fintype V] [Fintype W] (τ : Perm W →* Module.End K B)
    {n : ℕ} (a : Fin n → ℕ) :
    score (change e τ) a = score τ a := by
  obtain ⟨F,_,hF,hv,h0⟩ := characteristic (change e τ) n
  obtain ⟨G,_,hG,hw,h1⟩ := characteristic τ n
  rw [← hF,← hG]
  suffices F = G by rw [this]
  apply ext_fun
  intro b
  by_cases h : ∑ i, b i = Fintype.card W
  · obtain ⟨w,rfl⟩ := realize b h
    rw [hw,← frequencies e w,hv]
    exact transport _ _ e (f := LinearEquiv.refl K B) (fun _ _ => rfl) w
  · rw [h0 b (by rwa [Fintype.card_congr e]),h1 b h]

end Types

end Collisions

end
end CommutingLifts
