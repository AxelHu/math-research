module
public import CommutingLifts.FusionBasesFullLayers

/-!
# Recovering a given leading value in all terminal power images
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

open Module TestBox

variable {K V W R ι T : Type*} [Field K] [CharZero K] [CommRing R] [Fintype ι]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : ℕ → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
  [∀ i, FiniteDimensional K (B i)]
  {F : ℕ → Submodule K V} {p : ∀ i, F (i+1) →ₗ[K] B i}
  {H : T → Module.End K W} {x : ι → R} {S : T → Finset ι}

/-- V models the intertwiners with the filtered module. The layer maps need
only separate consecutive layers. A single lower bound on the dimension
then suffices to lift an arbitrary prescribed evaluation on any one layer. -/
theorem lift_value {n : ℕ} (bot : F 0 = ⊥) (top : F n = ⊤)
    (inc : ∀ i < n, F i ≤ F (i+1))
    (exactness : ∀ i < n, ∀ v : F (i+1), p i v = 0 ↔ v.val ∈ F i)
    (lower : ∑ i ∈ range n, finrank K (B i) ≤ finrank K V)
    (h : ∀ a, (x a)^2 = 0)
    (ev : V → R →+ W) (compatible : ∀ v, Intertwines x S H (ev v))
    {i : ℕ} (hi : i < n) {U : Type*} (read : W → U) (lead : B i → U)
    (commutes : ∀ v : F (i+1), read (ev v.val (∏ a, x a)) = lead (p i v))
    (g : B i) :
    ∃ w : W, read w = lead g ∧
      (∀ t : T, H t w = 0) ∧
      (∀ s t : T, ∀ k ≤ (separating (S s) (S t)).card,
        ∃ z : W, ((H s - H t)^k) z = w) := by
  obtain ⟨y, hy⟩ := Layers.full bot top inc exactness lower hi g
  refine ⟨ev y.val (∏ a, x a), (commutes y).trans (congrArg lead hy),
    (compatible y.val).joint h, ?_⟩
  exact fun s t _ hk => (compatible y.val).image h s t hk

end FusionBases

end
end CommutingLifts
