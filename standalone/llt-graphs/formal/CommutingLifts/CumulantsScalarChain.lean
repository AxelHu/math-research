module
public import CommutingLifts.CumulantsIntegralMaps

/-!
# Coefficient extension on the normalized chain maps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Coordinate Chains Matrix MvPolynomial Degree
open scoped Classical

variable {s : ℕ} {I K : Type*} [LinearOrder I] [Fintype I] [CommRing K] [IsDomain K]
    (F : System ℤ s I) (G : System K s I) (w : Part s → I → ℕ) (d : ℕ)

def extendCoeffs {n : ℕ} (v : F.diagram.Vec n) : G.diagram.Vec n :=
  fun e => scalar K (v ⟨e.1,e.2⟩)

def scalars (K : Type*) [CommRing K] {B : Type*} : (B → Pol ℤ s) →+ (B → Pol K s) where
  toFun x i := scalar K (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun i => map_add _ (x i) (y i)

def change (K : Type*) [CommRing K] {n : ℕ} (x : Term w d ℤ n) : Term w d K n :=
  fun i => (x i : K)

omit [LinearOrder I] [IsDomain K] in
theorem scalar_vec {B : Type*} (M : Matrix B I (Pol ℤ s)) (x : I → Pol ℤ s) :
    scalars K (M *ᵥ x) = M.map (scalar K) *ᵥ scalars K x := by
  funext b
  change scalar K (∑ i, M b i * x i) = ∑ i, scalar K (M b i) * scalar K (x i)
  simp only [map_sum,map_mul]

variable (he : ∀ π σ h, (F.T π σ h).map (scalar K) = G.T π σ h)

include he in
theorem extend_read {n : ℕ} (v : F.diagram.Vec n) (l : List (Part s)) :
    G.diagram.read (F.extendCoeffs G v) l = scalars K (F.diagram.read v l) := by
  by_cases h : Good n l
  · rw [G.diagram.read_good _ _ h,F.diagram.read_good _ _ h]
    let x : I → Pol ℤ s := fun i => v ⟨⟨l,h⟩,i⟩
    change G.T (l.headD ⊤) ⊥ bot_le *ᵥ scalars K x =
      scalars K (F.T (l.headD ⊤) ⊥ bot_le *ᵥ x)
    rw [scalar_vec,he]
  · rw [Diagram.read,Diagram.read,dite_eq_right h,dite_eq_right h,map_zero]

include he in
theorem extend_boundary {n : ℕ} (v : F.diagram.Vec n) :
    G.diagram.boundary n (F.extendCoeffs G v) =
      F.extendCoeffs G (F.diagram.boundary n v) := by
  apply G.diagram.ext
  intro l hl
  rw [G.diagram.boundary_good _ _ hl,F.extend_read G he,F.diagram.boundary_good _ _ hl,
    ← map_delta]
  exact delta_eq _ _ fun t _ => F.extend_read G he v t

omit [LinearOrder I] [IsDomain K] in
theorem scalar_build {a : ℕ} (x : Mon (Fin s) a d → ℤ) :
    scalar K (build a d x) = build a d (fun i => (x i : K)) := by
  apply MvPolynomial.ext
  intro m
  rw [scalar,coeff_map,coeff_build,coeff_build]
  split
  · rfl
  · exact map_zero _

theorem extend_push {n : ℕ} (x : Term w d ℤ n) :
    F.extendCoeffs G (F.push w d n x) = G.push w d n (change w d K x) := by
  funext e
  exact scalar_build d (a := w (e.1.val.headD ⊤) e.2) (fun m => x ⟨e.1,e.2,m⟩)

include he in
theorem extend_diff (hf : F.Graded w) (hg : G.Graded w) {n : ℕ} (x : Term w d ℤ n) :
    change w d K (F.diff w d n x) = G.diff w d n (change w d K x) := by
  apply G.push_inj w d _
  rw [← F.extend_push G,← F.lifts w d hf,← F.extend_boundary G he,F.extend_push G,
    G.lifts w d hg]

end Restrictions.System

end Cumulants

end
end CommutingLifts
