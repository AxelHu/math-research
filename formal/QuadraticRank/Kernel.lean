import QuadraticRank.Powers

/-! The converse uses the largest invariant subspace killed by C. -/
noncomputable section
namespace QuadraticRank.Pencil

open Module
variable {K U X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

def invisible (E : End K U) (C : U →ₗ[K] Y) : Submodule K U where
  carrier := {u | ∀ n : ℕ, C ((E ^ n) u) = 0}
  add_mem' := by
    intro a b ha hb n
    rw [map_add, map_add, ha n, hb n, add_zero]
  zero_mem' := by
    intro n
    rw [map_zero, map_zero]
  smul_mem' := by
    intro c a ha n
    rw [map_smul, map_smul, ha n, smul_zero]

omit [FiniteDimensional K U] in
theorem closed (E : End K U) (C : U →ₗ[K] Y) (u : U)
    (hu : u ∈ invisible E C) : E u ∈ invisible E C := by
  intro n
  have h := hu (n+1)
  rw [pow_succ] at h
  exact h

/-- For one scalar, a preserved subspace containing the inputs and
killed by the outputs is enough to bound the full rank. -/
theorem of_invariant (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y)
    (W : Submodule K U) (stable : ∀ u ∈ W, E u ∈ W)
    (input : ∀ v, F v ∈ W) (output : ∀ u ∈ W, C u = 0) (x : K) :
    finrank K (block E F C 0 x).range ≤ finrank K U := by
  let B := block E F C 0 x
  let i := W.subtype.prodMap (LinearMap.id : End K X)
  let top := ((x • (LinearMap.id : End K U) + E).coprod F).comp i
  have stays (p : W × X) : top p ∈ W := by
    exact W.add_mem (W.add_mem (W.smul_mem x p.1.property)
      (stable p.1 p.1.property)) (input p.2)
  let R := top.codRestrict W stays
  have included (p : R.ker) : i p ∈ B.ker := by
    rw [LinearMap.mem_ker]
    apply Prod.ext
    · exact congrArg Subtype.val (LinearMap.mem_ker.mp p.property)
    · simpa [B, block, i] using output p.val.1 p.val.1.property
  let j : R.ker →ₗ[K] B.ker := (i.comp R.ker.subtype).codRestrict B.ker included
  have hj : Function.Injective j := by
    intro a b h
    have h' : i a = i b := congrArg Subtype.val h
    have fst := congrArg Prod.fst h'
    have snd := congrArg Prod.snd h'
    exact Subtype.ext (Prod.ext (Subtype.ext fst) snd)
  have d := LinearMap.finrank_le_finrank_of_injective hj
  have u := R.finrank_range_add_finrank_ker
  have v := B.finrank_range_add_finrank_ker
  rw [finrank_prod] at u v
  have w : finrank K R.range ≤ finrank K W := R.range.finrank_le
  change finrank K B.range ≤ finrank K U
  omega

theorem of_powers (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y)
    (D : X →ₗ[K] Y) (hd : D = 0) (h : ∀ n : ℕ, ∀ v : X, C ((E^n) (F v)) = 0)
    (x : K) : finrank K (block E F C D x).range ≤ finrank K U := by
  rw [hd]
  exact of_invariant E F C (invisible E C) (closed E C)
    (fun v n => h n v) (fun _ hu => hu 0) x

/-- A sample of size strictly greater than the pivot dimension is
equivalent to the rank bound for the entire pencil, over any field. -/
theorem test_iff {S : Finset K} (many : finrank K U < S.card)
    (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y) (D : X →ₗ[K] Y) :
    (∀ x ∈ S, finrank K (block E F C D x).range ≤ finrank K U) ↔
    ∀ x, finrank K (block E F C D x).range ≤ finrank K U := by
  constructor
  · intro h
    obtain ⟨hd,hpow⟩ := finite_test many E F C D h
    exact of_powers E F C D hd hpow
  · exact fun h x _ => h x

end QuadraticRank.Pencil
