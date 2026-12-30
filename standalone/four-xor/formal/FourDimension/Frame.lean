module

public import FourDimension.Transport

@[expose] public section

noncomputable section

namespace FourDimension

open FourGame FourReverse FourClasses


open Equiv

variable {E G : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup G] {D : Diagonal G} {s : G × G → Angle}

/-- Normalized, commuting between sites, with no scalar-commutation
assumption at a single site. -/
structure Frame (G E : Type*) [AddCommGroup G] [AddCommGroup E] [Module ℂ E] where
  U : I → G → E ≃ₗ[ℂ] E
  norm : ∀ i, (U i 0).toEquiv = 1
  sites : ∀ {i j}, i ≠ j → ∀ x y, Commute (U i x).toEquiv (U j y).toEquiv

namespace Frame

variable (A : Frame G E) (D : Diagonal G) (s : G × G → Angle)

def op (i : I) (x : G) := (A.U i x).toLinearMap

def row (z : G × G) : E →ₗ[ℂ] E :=
  let V := fun i => A.op i (D.questions i z)
  (V 0).comp ((V 1).comp ((V 2).comp (V 3)))

def comm (i : I) (t : G × G) : E →ₗ[ℂ] E :=
  (A.op i t.1).comp ((A.op i t.2).comp
    ((A.U i t.1).symm.toLinearMap.comp (A.U i t.2).symm.toLinearMap))

def solutions : Submodule ℂ E where
  carrier := {v | ∀ z, A.row D z v = cis (s z) • v}
  zero_mem' z := by rw [map_zero, smul_zero]
  add_mem' := by
    intro v w hv hw z
    rw [map_add, hv z, hw z, smul_add]
  smul_mem' := by
    intro a v hv z
    rw [map_smul, hv z, smul_comm]

def Stable (i : I) (S : Submodule ℂ E) : Prop :=
  ∀ t, (∀ v ∈ S, A.U i t v ∈ S) ∧ ∀ v ∈ S, (A.U i t).symm v ∈ S

variable {D s}

def model {v : E} (hv : v ≠ 0) (hw : v ∈ A.solutions D s) :
    Model D.questions s E where
  state := v
  scalar := phaseAction E
  zero := phase_zero
  add := phase_add
  faithful := phase_faithful hv
  V i x := (A.U i x).toEquiv
  norm := A.norm
  sites := A.sites
  central a i x :=
    Perm.ext fun y => (map_smul (A.U i x) (cis a) y).symm
  win z := hw z

lemma stable_comm (i : I) {S : Submodule ℂ E} (hs : A.Stable i S)
    (t : G × G) {v : E} (hv : v ∈ S) : A.comm i t v ∈ S :=
  (hs t.1).1 _ ((hs t.2).1 _ ((hs t.1).2 _ ((hs t.2).2 _ hv)))

lemma win_comm [Finite G] (i : I) (t : G × G) {v : E} (hv : v ∈ A.solutions D s) :
    A.comm i t v ∈ A.solutions D s := by
  by_cases h : v = 0
  · rw [h, map_zero]
    exact Submodule.zero_mem _
  intro z
  have e : A.comm i t (A.row D z v) = A.row D z (A.comm i t v) :=
    (A.model h hv).moves_at_row (can_ask D) i t.1 t.2 z
  rw [← e, hv z, map_smul]

lemma comm_win [Finite G] (i : I) (t u : G × G) {v : E} (hv : v ∈ A.solutions D s) :
    A.comm i t (A.comm i u v) = A.comm i u (A.comm i t v) := by
  by_cases h : v = 0
  · simp [h]
  exact (A.model h hv).commute_on_state (can_ask D) i t.1 t.2 u.1 u.2

end Frame

end FourDimension
