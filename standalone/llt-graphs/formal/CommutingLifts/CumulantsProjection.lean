module
public import CommutingLifts.CumulantsColors

/-!
# Triangular elimination on words and the projected diagram
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Elimination

open Finset Matrix

variable {W R S V M : Type*} [LinearOrder W] [Fintype W]
  [CommRing R] [CommRing S] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module S M]
  {φ : R →+* S}

def Earlier (X : V →ₗ[R] (W → R)) (v : V) (w : W) : Prop :=
  ∀ u, u < w → X v u = 0

/-- The first nonzero word of a nonzero spline. -/
theorem first (X : V →ₗ[R] (W → R)) (sep : Function.Injective X)
    (v : V) (hv : v ≠ 0) : ∃ w, Earlier X v w ∧ X v w ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun w => X v w ≠ 0)
  have hn : s.Nonempty := by
    by_contra hl
    apply hv
    apply sep
    rw [map_zero]
    funext w
    by_contra hx
    exact hl ⟨w, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  refine ⟨s.min' hn, ?_, (mem_filter.mp (s.min'_mem hn)).2⟩
  intro u hu
  by_contra h
  exact hu.not_ge (s.min'_le _ (mem_filter.mpr ⟨mem_univ _, h⟩))

/-- Membership on all triangular generators implies membership on
the full semilinear image. No choice of equivariant lifts is required. -/
theorem image (X : V →ₗ[R] (W → R)) (sep : Function.Injective X)
    (L : Submodule R V) (Ψ : V →ₛₗ[φ] M) (N : Submodule S M) (G : W → V)
    (inside : ∀ w, G w ∈ L) (early : ∀ w, Earlier X (G w) w)
    (lead : ∀ w v, v ∈ L → Earlier X v w → X (G w) w ∣ X v w)
    (known : ∀ w, Ψ (G w) ∈ N)
    (v : V) (hv : v ∈ L) : Ψ v ∈ N := by
  have h (w : W) : ∀ z, z ∈ L → Earlier X z w → Ψ z ∈ N := by
    induction w using (wellFounded_gt (α := W)).induction with
    | h w ih =>
      intro z hz he
      obtain ⟨a, ha⟩ := lead w z hz he
      let t := z - a • G w
      have ht : t ∈ L := L.sub_mem hz (L.smul_mem _ (inside w))
      have hbefore (u : W) (hu : u ≤ w) : X t u = 0 := by
        unfold t
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases hu.eq_or_lt with rfl | hu
        · rw [ha, mul_comm, sub_self]
        · rw [he u hu, early w u hu, mul_zero, sub_zero]
      have him : Ψ t ∈ N := by
        by_cases hzero : t = 0
        · rw [hzero, map_zero]
          exact N.zero_mem
        obtain ⟨u, hu, hne⟩ := first X sep t hzero
        exact ih u (lt_of_not_ge fun hle => hne (hbefore u hle)) t ht hu
      have hsum := N.add_mem him (N.smul_mem (φ a) (known w))
      unfold t at hsum
      rwa [map_sub, map_smulₛₗ, sub_add_cancel] at hsum
  by_cases hzero : v = 0
  · rw [hzero, map_zero]
    exact N.zero_mem
  obtain ⟨w, hw, _⟩ := first X sep v hzero
  exact h w v hv hw

end Elimination


namespace Elimination

open Matrix PairTable Restrictions Coordinate

variable {W R S V I J K : Type*} [LinearOrder W] [Fintype W]
  [CommRing R] [CommRing S] [AddCommGroup V] [Module R V] [Fintype J]
  [LinearOrder I] [Fintype I] {s : ℕ} {D : Data S s I J}

/-- Source data and a single semilinear projection. The good rows have
indices I and the full collection of words has indices W. Basis signs on
valid generators may be chosen independently for each partition. -/
structure Projection (D : Data S s I J) (R V W : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] [LinearOrder W] where
  X : V →ₗ[R] (W → R)
  sep : Function.Injective X
  φ : R →+* S
  Ψ : V →ₛₗ[φ] (I → S)
  keep : I → W
  mono : StrictMono keep
  L : Part s → Submodule R V
  res : ∀ b a, a ≤ b → L b ≤ L a
  G : Part s → W → V
  inside : ∀ b w, G b w ∈ L b
  early : ∀ b w, Earlier X (G b w) w
  lead : ∀ b w v, v ∈ L b → Earlier X v w → X (G b w) w ∣ X v w
  bad : ∀ b w, w ∉ Set.range keep → Ψ (G b w) = 0
  initial : ∀ v i, (∀ j, j ≤ keep i → X v j = 0) → Ψ v i = 0
  value : ∀ b i, Ψ (G b (keep i)) i = D.total b (D.inv i)
  content : ∀ b v, v ∈ L b → ∀ i, D.total b D.shift ∣ Ψ v i

namespace Projection

variable (P : Projection D R V W)

def table (b : Part s) : Matrix I I S := Matrix.of fun i j => P.Ψ (P.G b (P.keep j)) i

omit [Fintype W] in
theorem triangular (b : Part s) : (P.table b).IsLowerTriangular := by
  intro i j hij
  apply P.initial
  intro u hu
  exact P.early _ _ _ (hu.trans_lt (P.mono (show i < j from hij)))

theorem spans (b : Part s) (v : V) (hv : v ∈ P.L b) :
    P.Ψ v ∈ LinearMap.range (P.table b).mulVecLin := by
  refine image P.X P.sep (P.L b) P.Ψ _ (P.G b) (P.inside b) (P.early b) (P.lead b) ?_ v hv
  intro w
  by_cases h : w ∈ Set.range P.keep
  · obtain ⟨j, rfl⟩ := h
    exact ⟨Pi.single j 1, by rw [mulVecLin_apply, mulVec_single_one]; rfl⟩
  · rw [P.bad _ _ h]
    exact Submodule.zero_mem _

theorem transition (b a : Part s) (h : a ≤ b) :
    ∃ U, P.table b = P.table a * U := by
  have hcol (j : I) := P.spans a _ (P.res _ _ h (P.inside b (P.keep j)))
  choose u hu using hcol
  refine ⟨Matrix.of (fun i j => u j i), Matrix.ext (fun i j => ?_)⟩
  exact (congrFun (hu j) i).symm

def rows : D.Rows where
  L := P.table
  lower := P.triangular
  diag := P.value
  inc := P.transition
  div b i j := P.content _ _ (P.inside b (P.keep j)) i

variable [IsDomain S] [DecompositionMonoid S] [CommRing K] [IsDomain K]
  (q : S →+* Pol K s) (hd : ∀ e, q (D.z e) = color (D.left e) - color (D.right e))

/-- From word pivots and ambient divisibility all the way to exact
relative cochains, without assuming the normalized inclusions. -/
theorem exact (i : ℕ) (hi : i ≠ s)
    (v : (P.rows.restrictions q hd).diagram.Vec (i+1))
    (hv : (P.rows.restrictions q hd).diagram.boundary (i+1) v = 0) :
    ∃ u, v = (P.rows.restrictions q hd).diagram.boundary i u :=
  P.rows.exact q hd i hi v hv

end Projection
end Elimination

end Cumulants

end
end CommutingLifts
