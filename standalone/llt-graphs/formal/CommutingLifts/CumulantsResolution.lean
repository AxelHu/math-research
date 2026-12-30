module
public import CommutingLifts.CumulantsChainHom
public import CommutingLifts.CumulantsIntegralModel

/-!
# Annihilators give homotopies on a projective resolution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cochains
open LinearMap
open scoped Classical

variable {R : Type*} [CommRing R] {s i k : ℕ}
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {C : Cochains R V}

/-- An elementary filter by an ordered regular sequence. -/
structure Parameters (R : Type*) [CommRing R] (s : ℕ) where
  x : ℕ → R
  J : ℕ → Ideal R
  base : J 0 = ⊥
  step : ∀ k, k < s → ∀ a, a ∈ J (k+1) ↔ ∃ b, a - x k * b ∈ J k
  cancel : ∀ k, k < s → ∀ a, x k * a ∈ J k → a ∈ J k

/-- A resolution whose last cokernel is killed by the indicated parameters. -/
structure Resolution (C : Cochains R V) (P : Parameters R s) : Prop where
  trunc : ∀ v, C.d (s+1) v = 0
  exact : ∀ j, j < s → ∀ v, C.d (j+1) v = 0 → ∃ u, C.d j u = v
  kill : ∀ j, j < s → ∀ v, ∃ u, C.d s u = P.x j • v

/-- Lifting into a specified image, without sufficient hypotheses to split it. -/
theorem factor {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z] [Module.Projective R X]
    (f : X →ₗ[R] Y) (g : Z →ₗ[R] Y) (hf : ∀ v, ∃ u, g u = f v) :
    ∃ a : X →ₗ[R] Z, ∀ v, g (a v) = f v := by
  obtain ⟨a,ha⟩ := Module.projective_lifting_property g.rangeRestrict
    (f.codRestrict g.range hf) (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩)
  exact ⟨a, fun v => congrArg Subtype.val (LinearMap.congr_fun ha v)⟩

theorem factor_mod {X : Type*} [AddCommGroup X] [Module R X] [Module.Projective R X]
    {P : Parameters R s} (hk : k < s) (f : X →ₗ[R] R) (hf : ∀ v, f v ∈ P.J (k+1)) :
    ∃ a : X →ₗ[R] R, ∀ v, f v - P.x k * a v ∈ P.J k := by
  let g := (P.J k).mkQ
  obtain ⟨a,ha⟩ := factor (g.comp f) (g.comp (P.x k • LinearMap.id)) (fun v => by
    obtain ⟨b,hb⟩ := (P.step _ hk _).mp (hf v)
    exact ⟨b,Eq.symm (Submodule.Quotient.eq _ |>.mpr hb)⟩)
  exact ⟨a,fun v => (Submodule.Quotient.eq _).mp (ha v).symm⟩

namespace Resolution

variable {P : Parameters R s} (H : C.Resolution P)
    [∀ j, Module.Projective R (V j)]

include H in
theorem homotopy (hk : k < s) (hi : i ≤ s) :
    ∃ a : V (i+1) →ₗ[R] V i, ∃ b : V (i+2) →ₗ[R] V (i+1),
      ∀ v, P.x k • v = C.d i (a v) + b (C.d (i+1) v) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    obtain ⟨a,ha⟩ := factor (P.x k • LinearMap.id) (C.d s) (H.kill k hk)
    exact ⟨a,0,fun v => by rw [ha,LinearMap.zero_apply,add_zero]; rfl⟩
  | of_succ i hi ih =>
    obtain ⟨a,b,h⟩ := ih
    let f : Module.End R (V (i+1)) := P.x k • LinearMap.id - a.comp (C.d (i+1))
    have hf (v) : ∃ u, C.d i u = f v := by
      apply H.exact i hi
      have he := h (C.d (i+1) v)
      rw [C.dd,map_zero,add_zero] at he
      rw [show f v = P.x k • v - a (C.d (i+1) v) from rfl,map_sub,map_smul,he,sub_self]
    obtain ⟨c,hc⟩ := factor f _ hf
    exact ⟨c,a,fun v => by rw [hc]; exact (sub_add_cancel _ _).symm⟩

end Resolution
end Cochains

end Cumulants

end
end CommutingLifts
