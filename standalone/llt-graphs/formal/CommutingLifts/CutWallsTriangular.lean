module
public import CommutingLifts.CutWallsSplit
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Descending on one degree in the full and one-mark expansions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Slots
open TensorProduct

variable {K X Y : Type*} [Field K] [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y]

def strip (W : Submodule K (X ⊗[K] Y)) (R : Submodule K Y) : Submodule K X where
  carrier := {x | ∀ y ∈ R, x ⊗ₜ[K] y ∈ W}
  add_mem' := by
    intro x y hx hy v hv
    rw [add_tmul]
    exact W.add_mem (hx v hv) (hy v hv)
  zero_mem' := by intro y _; simp
  smul_mem' := by
    intro a x hx y hy
    rw [← smul_tmul']
    exact W.smul_mem a (hx y hy)

/-- An index u records a homogeneous input and the choice of a cross mark, if any.
J u lists the positions expanded as a difference. The signed term x u ∅
uses the degree-raising operator in every available position. -/
structure Expansion (ι U V : Type*) (P : Submodule K X) (R : Submodule K Y) where
  layer : ℕ → Submodule K X
  J : U → Finset ι
  degree : U → ℕ
  x : U → Finset ι → X
  y : V → Finset ι → Y
  exhaust : P ≤ ⨆ n, layer n
  leading : ∀ n, layer n ≤ Submodule.span K {w | ∃ u, degree u = n ∧ x u ∅ = w}
  lower : ∀ u D, D ⊆ J u → D ≠ ∅ → ∃ m < degree u, x u D ∈ layer m
  onto : ∀ y₀ ∈ R, ∃ v, y v ∅ = y₀
  stable : ∀ v D, y v D ∈ R

variable {ι U V : Type*} {P : Submodule K X} {R : Submodule K Y}
   (e : Expansion ι U V P R) (W : Submodule K (X ⊗[K] Y))

def total (u : U) (v : V) : X ⊗[K] Y :=
  ∑ D ∈ (e.J u).powerset, e.x u D ⊗ₜ[K] e.y v D

theorem descend (h : ∀ u v, total e u v ∈ W) :
    P ≤ strip W R := by
  refine e.exhaust.trans (iSup_le fun n => ?_)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine (e.leading n).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨u, rfl, rfl⟩ y₀ hy
    obtain ⟨v, rfl⟩ := e.onto _ hy
    have h₁ := h u v
    unfold total at h₁
    have empty : ∅ ∈ (e.J u).powerset := mem_powerset.mpr (empty_subset _)
    rw [← add_sum_erase _ _ empty] at h₁
    apply (W.add_mem_iff_left _).mp h₁
    apply W.sum_mem
    intro D hD
    obtain ⟨hd, hD'⟩ := mem_erase.mp hD
    obtain ⟨m, hm, hx⟩ := e.lower _ _ (mem_powerset.mp hD') hd
    exact (ih m hm hx) _ (e.stable v D)

theorem pairs (h : ∀ u v, total e u v ∈ W) (x : X) (hx : x ∈ P)
    (y : Y) (hy : y ∈ R) : x ⊗ₜ[K] y ∈ W :=
  descend e W h hx _ hy

end Slots

end CutWalls

end
end CommutingLifts
