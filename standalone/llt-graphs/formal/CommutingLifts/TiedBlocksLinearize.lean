module
public import CommutingLifts.TiedBlocksCompanion

/-!
# Evaluation on the companion presents the polynomial quotient exactly
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Pair

def g : (ℕ → A.neg) →ₗ[K] G A :=
  (ev (t A) (R+1+(R+1))).comp (lift (e A))

theorem gs (f : ℕ → A.neg) : g A (v (K := K) f) = t A (g A f) := by
  rw [g, comp_apply, comp_apply, lift_v, ev_shift (nil A)]

theorem g_head (m : A.neg) : g A (headOnly (K := K) m) = e A m := by
  have he : lift (e A) (headOnly (K := K) m) = headOnly (K := K) (e A m) := by
    ext i <;> cases i <;> simp
  rw [g, comp_apply,he,ev_head (nil A)]

theorem surj : Function.Surjective (g A) := by
  rintro ⟨a,b⟩
  refine ⟨headOnly (K := K) a + v (K := K) (headOnly (K := K) b),?_⟩
  rw [map_add, gs, g_head, g_head]
  apply Prod.ext
  · change a + (-piOp A 0) = a
    simp
  · change (0 : A.neg) + (b + sigmaOp A 0) = b
    simp

theorem expand (b : ℕ → A.neg) :
    v (K := K) (v (K := K) b - lift (sigmaOp A) b) + lift (piOp A) b = poly A b := by
  rw [poly, LinearMap.add_apply, LinearMap.sub_apply,pow_two,
    mul_apply_eq_comp,mul_apply_eq_comp,map_sub,lift_v]

theorem linearize (a b f : ℕ → A.neg) :
    delta (t A) (fun i => (a i, b i)) = lift (e A) f ↔
      (v (K := K) a + lift (piOp A) b = f ∧ v (K := K) b = a + lift (sigmaOp A) b) := by
  have he : v (K := K) (fun i => (a i,b i)) =
      fun i => (v (K := K) a i, v (K := K) b i) := by
    ext i <;> cases i <;> rfl
  rw [delta,LinearMap.sub_apply,he]
  have h (i : ℕ) :
      (v (K := K) a i, v (K := K) b i) - t A (a i,b i) = e A (f i) ↔
      v (K := K) a i + piOp A (b i) = f i ∧ v (K := K) b i = a i + sigmaOp A (b i) := by
    change ((v (K := K) a i - -piOp A (b i), v (K := K) b i - (a i + sigmaOp A (b i))) =
      (f i,0)) ↔ _
    rw [Prod.mk.injEq,sub_neg_eq_add,sub_eq_zero]
  rw [funext_iff,funext_iff (f := v (K := K) a + lift (piOp A) b),
    funext_iff (f := v (K := K) b),← forall_and]
  exact forall_congr' h

theorem g_exact (f : ℕ → A.neg) : g A f = 0 ↔ ∃ b, poly A b = f := by
  rw [g,comp_apply,ev_ker (nil A)]
  constructor
  · rintro ⟨u,h⟩
    let a : ℕ → A.neg := fun i => (u i).1
    let b : ℕ → A.neg := fun i => (u i).2
    obtain ⟨ha,hb⟩ := (linearize A a b f).mp h
    refine ⟨b,?_⟩
    rw [← expand, hb, add_sub_cancel_right, ha]
  · rintro ⟨b,rfl⟩
    exact ⟨_,(linearize A _ b _).mpr ⟨expand A b, (sub_add_cancel ..).symm⟩⟩

theorem poly_v (f : ℕ → A.neg) :
    poly A (v (K := K) f) = v (K := K) (poly A f) := by
  simp only [poly,LinearMap.add_apply,LinearMap.sub_apply,pow_two,mul_apply_eq_comp,
    lift_v,map_add,map_sub]

def pencil : Pencil K A.neg (G A) where
  p := poly A
  t := t A
  g := g A
  surj := surj A
  exact := g_exact A
  ps := poly_v A
  gs := gs A

end Pair

end TiedBlocks

end
end CommutingLifts
