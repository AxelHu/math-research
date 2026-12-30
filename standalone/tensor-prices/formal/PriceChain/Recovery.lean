module
public import PriceChain.Rank
public import PriceChain.Odd

@[expose] public section

/-!
# Rigidity of the initial forms at minimum dimension

The trajectories can always be recorded in the span of their initial
positions. Once this is the full space, the original C is symmetric,
so we can also record the trajectories in a complement of its radical.
At equality neither operation may lower the dimension. We consequently
recover a unique successor operator on the entire original space.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] {C D : Form K X} {n : ℕ}

def firstRecord (C D : Form K X) (n : ℕ) :
    Record (moments C D n) (C.restrict (LinearMap.range (point C D n 0))) where
  pos i x := ⟨x.val i,⟨⟨_,tail_mem x.property i⟩,by rw [point_eq]; exact congrArg x.val (Nat.zero_add _)⟩⟩
  pairing i j x y := x.property.1.slide y.property.1 i j
  shift y := ⟨⟨_,tail_mem y.property 1⟩,fun _ => rfl⟩

def projectedRecord (C D : Form K X) (n : ℕ) (L : Submodule K X) (p : X →ₗ[K] L)
    (hp : ∀ x y, C.restrict L (p x) (p y) = C x y) :
    Record (moments C D n) (C.restrict L) where
  pos i x := p (x.val i)
  pairing i j x y := (hp _ _).trans (x.property.1.slide y.property.1 i j)
  shift y := ⟨⟨_,tail_mem y.property 1⟩,fun _ => rfl⟩

structure Recovered (C D : Form K X) (n : ℕ) where
  symm : C.IsSymm
  nondeg : C.Nondegenerate
  op : End K X
  self : LinearMap.IsSelfAdjoint C op
  second : ∀ x y, D x y = C (op x) y
  stop : op ^ n = 0
  powers : ∀ (x : active C D n) i, (op ^ i) (x.val 0) = x.val i
  onto : Function.Surjective (point C D n 0)

variable [FiniteDimensional K X]

theorem recover_minimal
    (h : ∀ L : Submodule K X, Record (moments C D n) (C.restrict L) →
      finrank K X ≤ finrank K L) : Nonempty (Recovered C D n) := by
  have full : LinearMap.range (point C D n 0) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (h _ (firstRecord C D n)))
  have onto := LinearMap.range_eq_top.mp full
  have hs : C.IsSymm := by
    constructor
    intro x y
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    exact u.property.2 _ v.property.1
  obtain ⟨L,hL⟩ := (LinearMap.ker C).exists_isCompl
  have hp := (residual_complement hs hL.symm).2
  have he : L = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (h _ (projectedRecord C D n L _ hp)))
  have hn : C.Nondegenerate := by
    have hi := hL.inf_eq_bot
    rw [he,inf_top_eq] at hi
    exact LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr hi
  obtain ⟨s,hf⟩ := LinearMap.exists_rightInverse_of_surjective _ full
  let P := (point C D n 1).comp s
  have hr (x : X) : Step C D x (P x) := by
    have h0 : (s x).val 0 = x := LinearMap.congr_fun hf x
    have h1 := (s x).property.1.step 0
    rw [h0] at h1
    exact h1
  have hpow (x : active C D n) (i : ℕ) : (P ^ i) (x.val 0) = x.val i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,ih]
      apply sub_eq_zero.mp
      apply hn.1
      intro y
      rw [map_sub,LinearMap.sub_apply, ← (hr (x.val i) y).1, (x.property.1.step i y).1,sub_self]
  refine ⟨⟨hs,hn,P,fun x y => ((hr x y).1).symm.trans (hr y x).2,
    fun x y => (hr x y).1,?_,hpow,onto⟩⟩
  exact LinearMap.ext fun x => by
    obtain ⟨u,rfl⟩ := onto x
    rw [point_eq,hpow,u.property.1.stop n le_rfl]
    rfl

theorem recover_last {k : ℕ} (h : moments C D n k ≠ 0)
    (hd : finrank K X = k+1) : Nonempty (Recovered C D n) :=
  recover_minimal fun _ R => hd.le.trans (R.nonzero h (moments_stop C D n).choose_spec)

theorem recover_fixed [Finite K] [CharP K 2]
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) C) (block (twist K n 1) D))
    (hd : finrank K X = n * (n-1) / 2) : Nonempty (Recovered C D n) :=
  recover_minimal fun _ R => hd.le.trans
    (R.total (moments_symm C D n) (fun _ hk => pencil_witness h hk))

end
end PhasePrices.Chain
