module
public import CommutingLifts.CumulantsContraction
public import CommutingLifts.CumulantsDivision
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Triangular diagrams on color partitions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions

open Coordinate Matrix

abbrev Clr (s : ℕ) := Option (Fin s)
abbrev Part (s : ℕ) := Setoid (Clr s)

variable {s : ℕ} {K I : Type*} [CommRing K] [IsDomain K] [LinearOrder I] [Fintype I]

theorem color_inj : Function.Injective (color (s := s) (K := K)) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (MvPolynomial.X_ne_zero _ h.symm).elim
  · exact (MvPolynomial.X_ne_zero _ h).elim
  · exact congrArg some (MvPolynomial.X_injective h)

theorem partitions_finite (s : ℕ) : Finite (Part s) := by
  let f := fun p : Part s => p.r
  exact Finite.of_injective f fun _ _ h =>
    Setoid.ext fun a b => Iff.of_eq (congrFun (congrFun h a) b)

/-- b is a coarser partition and a is a refinement. -/
def Split (b a : Part s) (i j : Clr s) : Prop := b i j ∧ ¬ a i j

/-- Triangular diagram over the actual partition lattice.  The coordinates
in the fibers are indexed by I, in the common order of the valid words. -/
structure System (K : Type*) [CommRing K] (s : ℕ) (I : Type*) [LinearOrder I] [Fintype I] where
  T : ∀ b a : Part s, a ≤ b → Matrix I I (Pol K s)
  unit : ∀ a, T a a le_rfl = 1
  comp : ∀ b a c (h : a ≤ b) (g : c ≤ a),
    T a c g * T b a h = T b c (g.trans h)
  lower : ∀ b a h, (T b a h).IsLowerTriangular
  diag : ∀ b a h i, Factored color (Split b a) (T b a h i i)

namespace System

variable (F : System K s I)

omit [IsDomain K] in
theorem det_factors (b a : Part s) (h : a ≤ b) :
    Factored color (Split b a) (F.T b a h).det := by
  rw [Matrix.det_of_isLowerTriangular _ (F.lower _ _ _)]
  exact Factored.prod (fun i _ => F.diag b a h i)

theorem injective (b a : Part s) (h : a ≤ b) : Function.Injective (F.T b a h).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  exact (F.det_factors _ _ _).nonzero color_inj (fun i hi => hi.2 (a.refl i))

/-- Realize all modules in the discrete one. In particular no embedding
in the original space of permutation-valued functions is needed. -/
def diagram : Chains.Diagram (Part s) (Pol K s) (I → Pol K s) where
  B _ := I
  emb b := (F.T b ⊥ bot_le).mulVecLin
  inj b := F.injective b ⊥ bot_le
  res a b h := by
    intro v hv
    obtain ⟨u, rfl⟩ := hv
    refine ⟨(F.T b a h) *ᵥ u, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, F.comp]


theorem clears_meet (η : Part s) (a : Pol K s)
    (hd : ∀ b, (F.T b (b ⊓ η) inf_le_left).det ∣ a) :
    F.diagram.Clears (fun b => b ⊓ η) a := by
  intro b v hv
  obtain ⟨u, rfl⟩ := hv
  change I → Pol K s at u
  obtain ⟨w, hw⟩ := Division.clear _ _ (hd b) u
  refine ⟨w, ?_⟩
  change (F.T b ⊥ bot_le) *ᵥ w = a • ((F.T (b ⊓ η) ⊥ bot_le) *ᵥ u)
  rw [← mulVec_smul, ← hw, mulVec_mulVec, F.comp]

theorem certificate : F.diagram.AcrossCuts := by
  intro S hbase hrest
  let η := Setoid.ker (fun i : Clr s => i ∈ S)
  have hη : η ≠ ⊤ := by
    obtain ⟨i, hi⟩ := hrest
    intro h
    have hr : η none i := by rw [h]; trivial
    exact hi ((Setoid.ker_def.mp hr) ▸ hbase)
  let E := fun i j => i ∈ S ∧ j ∉ S
  have orient (b : Part s) (i j : Clr s) (he : Split b (b ⊓ η) i j) :
      E i j ∨ E j i := by
    have hx : (i ∈ S) ≠ (j ∈ S) := fun h => he.2 ⟨he.1, Setoid.ker_def.mpr h⟩
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · exact (hx (propext (iff_of_true hi hj))).elim
    · exact .inl ⟨hi,hj⟩
    · exact .inr ⟨hj,hi⟩
    · exact (hx (propext (iff_of_false hi hj))).elim
  let detAt := fun b => (F.T b (b ⊓ η) inf_le_left).det
  let :=  partitions_finite s
  let :=  Fintype.ofFinite (Part s)
  have h : Factored color E (∏ b, detAt b) :=
    Factored.prod fun b _ => (F.det_factors _ _ _).orient (orient b)
  obtain ⟨L, hL, hd⟩ := h
  exact ⟨η, hη, L, hL, F.clears_meet η _ fun b =>
    (Finset.dvd_prod_of_mem detAt (Finset.mem_univ b)).trans hd⟩

/-- A triangular family whose diagonal entries factor along newly
separated color pairs has exact normalized relative cochains below top. -/
theorem exact (i : ℕ) (hi : i < s)
    (v : F.diagram.Vec (i+1)) (hv : F.diagram.boundary (i+1) v = 0) :
    ∃ u, v = F.diagram.boundary i u :=
  F.diagram.exact_below F.certificate i hi v hv

end System
end Restrictions

end Cumulants

end
end CommutingLifts
