module
public import PriceChain.Copies
public import PriceChain.Discriminant

@[expose] public section

/-!
# A leading form of odd rank

At the final power of a chain only the last coordinates remain.
For a common auxiliary one can discard the radical before computing
the determinant. For unequal auxiliaries, vanishing of either
auxiliary leading pairing alone would give a square.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E U X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {A : Form K E} {G : Form K U}
    {B : Form K X} {D : Form K Y} {ν : K} {n : ℕ}

structure Leading (A : Form K E) (G : Form K U) where
  proj : E →ₗ[K] U
  embed : U →ₗ[K] E
  down : ∀ x y, A x y = G (proj x) (proj y)
  up : ∀ x y, A (embed x) (embed y) = G x y
  perfect : G.Nondegenerate

def singleLeading (K : Type*) [Field K] (hn : 0 < n) :
    Leading (base K n (n-1)) (LinearMap.mul K K) where
  proj := finalCoordinate K hn
  embed := LinearMap.single K (fun _ => K) (⟨n-1,by omega⟩ : Fin n)
  down := base_top hn
  up x y := by
    change base K n (n-1) (Pi.single _ x) (Pi.single _ y) = x * y
    rw [base_top hn, Pi.single_eq_same, Pi.single_eq_same]
  perfect := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    exact fun x hx => (mul_one x).symm.trans (hx 1)

def manyLeading (K I : Type*) [Field K] [Fintype I] (hn : 0 < n) :
    Leading (copies I (base K n) (n-1)) (dot K I) where
  proj := LinearMap.pi fun i => (singleLeading K hn).proj.comp (LinearMap.proj i)
  embed := LinearMap.pi fun i => (singleLeading K hn).embed.comp (LinearMap.proj i)
  down x y := sum_congr rfl (fun i _ => (singleLeading K hn).down (x i) (y i))
  up x y := sum_congr rfl (fun i _ => (singleLeading K hn).up (x i) (y i))
  perfect := dot_nondegenerate K I

variable [FiniteDimensional K U]

theorem Leading.fixed [FiniteDimensional K X] (L : Leading A G) (ho : Odd (finrank K U))
    (hs : B.IsSymm) (f : E × X →ₗ[K] E × X)
    (hf : ∀ x y, block (ν • A) B (f x) (f y) = block A B x y) :
    IsSquare ν := by
  let i := L.embed.prodMap (LinearMap.id (R := K) (M := X))
  let p := L.proj.prodMap (LinearMap.id (R := K) (M := X))
  apply square_with_auxiliary L.perfect hs ho (p.comp (f.comp i))
  intro x y
  change ν * G (L.proj (f (i x)).1) (L.proj (f (i y)).1) +
    B (f (i x)).2 (f (i y)).2 = G x.1 y.1 + B x.2 y.2
  rw [← L.down, ← L.up]
  exact hf (i x) (i y)

lemma Leading.bare (L : Leading A G) (ho : Odd (finrank K U))
    (f : E →ₗ[K] E) (hf : ∀ x y, ν * A (f x) (f y) = A x y) :
    IsSquare ν := by
  let g := f.prodMap (LinearMap.id (R := K) (M := K))
  refine L.fixed (ν := ν) ho (B := 0) LinearMap.BilinForm.isSymm_zero g ?_
  intro x y
  exact congrArg (· + (0 : K)) (hf x.1 y.1)

theorem Leading.both (L : Leading A G) (ho : Odd (finrank K U)) (hn : ¬ IsSquare ν)
    (e : (E × X) ≃ₗ[K] (E × Y))
    (he : ∀ x y, block (ν • A) D (e x) (e y) = block A B x y) : B ≠ 0 ∧ D ≠ 0 := by
  constructor
  · intro hb
    have hv : ν ≠ 0 := fun h => hn (h ▸ IsSquare.zero)
    let f := (LinearMap.fst K E X).comp (e.symm.toLinearMap.comp (LinearMap.inl K E Y))
    refine hn (isSquare_inv.mp (L.bare ho f (ν := ν⁻¹) ?_))
    intro x y
    have h := he (e.symm (x,0)) (e.symm (y,0))
    rw [e.apply_symm_apply,e.apply_symm_apply,hb,block_apply,block_apply,map_zero] at h
    change ν * A x y + 0 = A (f x) (f y) + 0 at h
    rw [← add_right_cancel h,inv_mul_cancel_left₀ hv]
  intro hd
  let f := (LinearMap.fst K E Y).comp (e.toLinearMap.comp (LinearMap.inl K E X))
  refine hn (L.bare ho f ?_)
  intro x y
  have h := he (x,0) (y,0)
  rw [hd,block_apply,block_apply,map_zero] at h
  exact add_right_cancel (b := (0 : K)) h

end
end PhasePrices.Chain
