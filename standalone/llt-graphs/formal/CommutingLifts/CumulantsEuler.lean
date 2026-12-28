module
public import CommutingLifts.CumulantsProjection
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Positive Euler multiplicities on any compatible finite slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cochains
open Module

section
variable {R K : Type*} [CommRing R] [CommRing K] {V U : ℕ → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

/-- A compatible summand, such as one fixed internal degree and a
projector on the symmetric group side. The maps need only commute
with differentials. In particular they need not be polynomial-linear. -/
structure Summand (C : Cochains R V) (B : Cochains K U) where
  incl : ∀ i, U i → V i
  proj : ∀ i, V i → U i
  recover : ∀ i v, proj i (incl i v) = v
  zero : ∀ i, incl i 0 = 0
  lift : ∀ i v, C.d i (incl i v) = incl (i+1) (B.d i v)
  descend : ∀ i w, proj (i+1) (C.d i w) = B.d i (proj i w)

def Below (C : Cochains R V) (s : ℕ) : Prop :=
  ∀ i, i < s → ∀ v : V (i+1), C.d (i+1) v = 0 → ∃ u, v = C.d i u

theorem Summand.inherit_exactness {C : Cochains R V} {B : Cochains K U}
    (L : C.Summand B) {s : ℕ} (h : C.Below s) : B.Below s := by
  intro i hi v hv
  have hz : C.d (i+1) (L.incl (i+1) v) = 0 := by rw [L.lift, hv, L.zero]
  obtain ⟨w, hw⟩ := h _ hi _ hz
  exact ⟨L.proj i w, by rw [← L.descend, ← hw, L.recover]⟩

end

variable {K : Type*} [Field K] {U : ℕ → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
variable (B : Cochains K U) [∀ i, Module.Finite K (U i)] {s : ℕ}

theorem middle_rank (h : B.Below s) (i : ℕ) (hi : i < s) :
    finrank K (LinearMap.range (B.d (i+1))) + finrank K (LinearMap.range (B.d i)) =
      finrank K (U (i+1)) := by
  have hr : LinearMap.range (B.d i) = LinearMap.ker (B.d (i+1)) := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact B.dd i v
    · intro v hv
      obtain ⟨u, hu⟩ := h _ hi _ hv
      exact ⟨u, hu.symm⟩
  rw [hr, LinearMap.finrank_range_add_finrank_ker]

/-- The alternating sum before the last term. -/
theorem frontier (h : B.Below s) (d : ℕ) (hd : d ≤ s) :
    (∑ i ∈ Finset.range d, (-1 : ℤ)^i * finrank K (U (i+1))) =
      -((-1 : ℤ)^d * finrank K (LinearMap.range (B.d d))) := by
  induction d with
  | zero => simp [B.zero]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih (by omega), ← B.middle_rank h d hd, Nat.cast_add,
      pow_succ]
    ring

/-- The Euler statistic with top-degree sign is a nonnegative integer. -/
theorem positive (h : B.Below s) :
    0 ≤ (-1 : ℤ)^s * ∑ i ∈ Finset.range (s+1), (-1 : ℤ)^i * finrank K (U (i+1)) := by
  rw [Finset.sum_range_succ, B.frontier h s le_rfl,
    ← mul_neg, ← mul_add, ← mul_assoc, ← mul_pow]
  have hle := (LinearMap.range (B.d s)).finrank_le
  simp only [neg_mul_neg, one_mul, one_pow]
  omega

end Cochains


namespace Elimination.Projection

open PairTable Restrictions Coordinate Module

variable {W R S V I J K : Type*} [LinearOrder W] [Fintype W]
  [CommRing R] [CommRing S] [AddCommGroup V] [Module R V] [Fintype J]
  [LinearOrder I] [Fintype I] {s : ℕ} {D : Data S s I J}
  [IsDomain S] [DecompositionMonoid S] [Field K]
  (P : Projection D R V W)
  (q : S →+* Pol K s) (hd : ∀ e, q (D.z e) = color (D.left e) - color (D.right e))
  {U : ℕ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
  [∀ i, Module.Finite K (U i)]

theorem positive (B : Cochains K U)
    (L : (P.rows.restrictions q hd).diagram.complex.Summand B) :
    0 ≤ (-1 : ℤ)^s * ∑ i ∈ Finset.range (s+1), (-1 : ℤ)^i * finrank K (U (i+1)) :=
  B.positive (L.inherit_exactness fun i hi => P.exact q hd i hi.ne)

end Elimination.Projection

end Cumulants

end
end CommutingLifts
