module
public import CommutingLifts.OrthogonalJetsWeights

/-!
# An elementwise chase for the two periodic rows of the incidence resolution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Periodic

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)]

/-- A horizontal resolution in nonnegative degrees with a commuting
two-periodic complex on each term. -/
structure Strip (R : Type*) [CommRing R] (C : ℕ → Type*) [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] where
  d : ∀ i, C (i+1) →ₗ[R] C i
  u : ∀ i, C i →ₗ[R] C i
  v : ∀ i, C i →ₗ[R] C i
  dd : ∀ i x, d i (d (i+1) x) = 0
  uv : ∀ i x, u i (v i x) = 0
  vu : ∀ i x, v i (u i x) = 0
  du : ∀ i x, d i (u (i+1) x) = u i (d i x)
  dv : ∀ i x, d i (v (i+1) x) = v i (d i x)

namespace Strip

variable (B : Strip R C)

/-- The incoming component of a zigzag is already a cycle modulo the
image of the first vertical operator. -/
def Entry : ∀ i, C i → Prop
  | 0, _ => True
  | i+1, x => ∃ y, B.d i x = B.u i y

structure ExactAwayFromOne (n : ℕ) : Prop where
  bounded : ∀ i, n < i → ∀ x : C i, x = 0
  horizontal : ∀ i y, B.d i y = 0 → ∃ z, y = B.d (i+1) z
  first : ∀ i y, B.u i y = 0 → ∃ z, y = B.v i z
  second : ∀ i, i ≠ 1 → ∀ x, B.Entry i x → B.v i x = 0 →
    ∃ z w, B.v (i+1) w = 0 ∧ x = B.u i z + B.d i w

variable {B} {n : ℕ}

/-- Climb by two columns, then remove the final two terms of the
zigzag. The possible failure in column one is never invoked. -/
theorem chase (h : B.ExactAwayFromOne n) (m i : ℕ)
    (hb : n < i+m) (hi : i ≠ 1) (x : C i) (hx : B.Entry i x)
    (y : C (i+1)) (hy : B.v i x = B.d i y) :
    ∃ z w, x = B.u i z + B.d i w := by
  induction m generalizing i with
  | zero =>
    exact ⟨0, 0, by rw [h.bounded i hb x, map_zero, map_zero, add_zero]⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := h.horizontal i (B.u (i+1) y) (by rw [B.du, ← hy, B.uv])
    obtain ⟨b, hb'⟩ := h.horizontal (i+1) (B.v (i+2) a) (by rw [B.dv, ← ha, B.vu])
    have he : B.Entry (i+2) a := ⟨y, ha.symm⟩
    obtain ⟨z, w, hz⟩ := ih (i+2) (by omega) (by omega) a he b hb'
    obtain ⟨p, hp⟩ := h.first (i+1) (y - B.d (i+1) z) (by
      rw [map_sub, ha, hz, map_add, B.dd, add_zero, B.du, sub_self])
    have hv : B.v i (x - B.d i p) = 0 := by
      rw [map_sub, hy, ← B.dv, ← hp, map_sub, B.dd, sub_zero, sub_self]
    have hen : B.Entry i (x - B.d i p) := by
      cases i with
      | zero => trivial
      | succ i =>
        obtain ⟨v, hv'⟩ := hx
        exact ⟨v, by rw [map_sub, B.dd, sub_zero, hv']⟩
    obtain ⟨l, t, _, ht⟩ := h.second i hi _ hen hv
    exact ⟨l, t+p, by rw [map_add, ← add_assoc, ← ht, sub_add_cancel]⟩

/-- On the horizontal cokernel the *other* vertical homology vanishes. -/
theorem cokernel (h : B.ExactAwayFromOne n)
    (x : C 0) (hx : B.v 0 x ∈ LinearMap.range (B.d 0)) :
    ∃ z, x - B.u 0 z ∈ LinearMap.range (B.d 0) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, w, hz⟩ := chase h (n+1) 0 (by omega) (by decide) x trivial y hy.symm
  exact ⟨z, w, by rw [hz, add_sub_cancel_left]⟩

/-- Lift an element of the kernel on the special fibre without choosing
a splitting of the free resolution. Regularity of the parameter is
required only on the horizontal cokernel. -/
theorem lift (h : B.ExactAwayFromOne n) (s : R)
    (hs : ∀ y, s • y ∈ LinearMap.range (B.d 0) → y ∈ LinearMap.range (B.d 0))
    (x y : C 0) (hxy : B.u 0 x - s • y ∈ LinearMap.range (B.d 0)) :
    ∃ z, B.u 0 (x - s • z) ∈ LinearMap.range (B.d 0) := by
  obtain ⟨a, ha⟩ := hxy
  have hv : B.v 0 y ∈ LinearMap.range (B.d 0) := by
    apply hs
    refine ⟨-B.v 1 a, ?_⟩
    rw [map_neg, B.dv, ha, map_sub, B.vu, map_smul, zero_sub, neg_neg]
  obtain ⟨z, hz⟩ := cokernel h y hv
  refine ⟨z, ?_⟩
  have ht := (LinearMap.range (B.d 0)).add_mem
    (show B.u 0 x - s • y ∈ LinearMap.range (B.d 0) from ⟨a, ha⟩)
    ((LinearMap.range (B.d 0)).smul_mem s hz)
  rw [smul_sub, ← add_sub_assoc, sub_add_cancel] at ht
  rw [map_sub, map_smul]
  exact ht

end Strip

end Periodic

end OrthogonalJets

end
end CommutingLifts
