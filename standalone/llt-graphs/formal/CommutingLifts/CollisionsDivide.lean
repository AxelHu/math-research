module
public import CommutingLifts.CollisionsGlue

/-!
# Factoring all normalizing powers along compatible cuts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)


open Bridge

variable {g} (D : g.Setting s) (π : Part s)

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem express (m : Pairs T → ℕ) :
    product D K π m = ∏ e : Pairs T,
      if joins D.c π e then delta K e ^ m e else 1 := by
  unfold product
  rw [← prod_filter]
  symm
  exact prod_subtype _ (fun i => by simp) (fun e => delta K e ^ m e)

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem normalize (m : Pairs T → ℕ) :
    inc (product (restrict p D) K π (m ∘ forget)) = ∏ e : Pairs (Subtype p),
      if joins D.c π (forget e) then delta K (forget e) ^ m (forget e) else 1 := by
  rw [express,map_prod]
  apply prod_congr rfl
  intro e _
  have he : joins (restrict p D).c π e ↔ joins D.c π (forget e) := Iff.rfl
  rw [he]
  split
  · rw [map_pow,delta,map_sub,inc,rename_X,rename_X]
    rfl
  · exact map_one _

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem scale_split (hp : Preserves p (Setoid.comap D.c π)) (m : Pairs T → ℕ) :
    product D K π m =
    inc (product (restrict p D) K π (m ∘ forget)) *
    inc (product (restrict (Outside p) D) K π (m ∘ forget)) := by
  rw [normalize,normalize,express]
  refine prod_split p (fun e => if joins D.c π e then delta K e ^ m e else 1) ?_
  intro e
  by_cases h : joins D.c π e
  · exact Or.inl (hp _ _ h)
  · exact Or.inr (ite_eq_right h)

end Split

end Collisions

end
end CommutingLifts
