module
public import CommutingLifts.CollisionsCenter

/-!
# Centering each block of the all-row image
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem center_delta {q : T → T} {e : Edge T} (h : q e.val.1 = q e.val.2) :
    center K q (delta K e) = delta K e :=
  center_difference K h

/-- Simultaneously subtract a single diagram coordinate on each block,
without choosing compatible triangular bases for the different blocks. -/
theorem recenter (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (π : Part s) (q : T → T) (hq : ∀ i j, π (D.c i) (D.c j) → q i = q j)
    {x : A.Word → MvPolynomial T K} (hx : x ∈ space D A K π) :
    (fun w => center K q (x w)) ∈ space D A K π := by
  obtain ⟨b,hb⟩ := Function.surjective_iff_hasRightInverse.mp hg
  let r := b ∘ q
  have htag : g.tag ∘ r = q := funext fun i => hb (q i)
  have hden : center K q (product D K π D.b) = product D K π D.b := by
    rw [product,map_prod]
    apply Finset.prod_congr rfl
    intro e _
    rw [map_pow,center_delta (hq _ _ e.property)]
  rw [member D A hc,D.image_iff A π hg] at hx ⊢
  obtain ⟨f,hf,he⟩ := hx
  refine ⟨fun y => center K (r ∘ g.tag) (f y),
    center_spl A (fun i j h => congrArg b (hq i j h)) hf,?_⟩
  funext w
  have h₀ : A.Spl (g.graph ⊥) f := g.forget A bot_le hf
  rw [← center_project A r h₀,htag,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,map_mul,hden]

/-- Subtract the second coordinate throughout the pair, and each other
coordinate from itself. Only one root remains. -/
def line (e : Edge T) (i : T) : T := if i = e.val.1 then e.val.2 else i

omit [Fintype T] in
theorem line_constant (hc : Function.Injective D.c) (e : Edge T) (i j : T)
    (h : onePair D.c e (D.c i) (D.c j)) : line e i = line e j := by
  rcases (merge_iff _ _ _ _).mp h with h|⟨a,b⟩|⟨a,b⟩
  · rw [hc h]
  · rw [hc a,hc b]
    simp [line,e.property.ne.symm]
  · rw [hc a,hc b]
    simp [line,e.property.ne.symm]

end Bridge

end Collisions

end
end CommutingLifts
