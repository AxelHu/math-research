module
public import CommutingLifts.MatroidTestsSlice
public import CommutingLifts.MatroidTestsFlats
public import CommutingLifts.CumulantsFunctor

/-!
# Restriction of a triangular LLT system to the flat lattice on a slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains Matrix

variable {s d : ℕ} {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    {P : Type*} [SemilatticeInf P] [OrderTop P]
    (S : Slice K s d) (A : System K s I)

namespace Slice

def matrix (b a : Part s) (h : a ≤ b) :=
  (A.T b a h).map S.subst

theorem unit (a : Part s) : S.matrix A a a le_rfl = 1 := by
  rw [matrix, A.unit]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem comp (b a c : Part s) (h : a ≤ b) (g : c ≤ a) :
    S.matrix A a c g * S.matrix A b a h = S.matrix A b c (g.trans h) := by
  simp only [matrix, ← Matrix.map_mul, A.comp]

theorem factors (b a : Part s) (h : a ≤ b) :
    Factored S.z (Split b a) (S.matrix A b a h).det := by
  obtain ⟨L,hL,hd⟩ := A.det_factors b a h
  refine ⟨L,hL,?_⟩
  have ha := map_dvd S.subst hd
  rw [map_list_prod, List.map_map] at ha
  simp only [Function.comp_def, map_sub, S.map_color] at ha
  change (S.subst.toRingHom.mapMatrix (A.T b a h)).det ∣ _
  rw [← RingHom.map_det]
  exact ha

theorem injective (b a : Part s) (h : a ≤ b) :
    Function.Injective (S.matrix A b a h).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  exact (S.factors A _ _ _).nonzero S.inj (fun i hi => hi.2 (a.refl i))

theorem graded {w : Part s → I → ℕ} (hw : A.Graded w)
    (b a : Part s) (h : a ≤ b) (i j) :
    Degree.slice (w a i) (w b j) (S.matrix A b a h i j) = S.matrix A b a h i j := by
  rw [matrix, Matrix.map_apply, S.map_slice, hw]

end Slice

namespace Flats

variable (F : Flats s d P)

/-- The discrete partition remains a common ambient space even when
it is not itself a flat of the quotient. -/
def diagram : Diagram P (Pol K d) (I → Pol K d) where
  B _ := I
  emb b := (S.matrix A (F.label b) ⊥ bot_le).mulVecLin
  inj b := S.injective A _ _ _
  res a b h := by
    rintro _ ⟨u,rfl⟩
    refine ⟨S.matrix A (F.label b) (F.label a) (F.gc.monotone_u h) *ᵥ u, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, S.comp]

variable [Fintype P]

def across (b a : P) :=
  S.matrix A (F.label b) (F.label (b ⊓ a)) (F.gc.monotone_u inf_le_left)

def scalar (a : P) : Pol K d := ∏ b, (F.across S A b a).det

theorem clears (a : P) :
    (F.diagram S A).Clears (fun b => b ⊓ a) (F.scalar S A a) := by
  rintro b _ ⟨u,rfl⟩
  change I → Pol K d at u
  obtain ⟨v,hv⟩ := Division.clear (F.across S A b a) (F.scalar S A a)
    (dvd_prod_of_mem (fun b => (F.across S A b a).det) (mem_univ b)) u
  refine ⟨v,?_⟩
  change S.matrix A (F.label b) ⊥ bot_le *ᵥ v =
    F.scalar S A a • (S.matrix A (F.label (b ⊓ a)) ⊥ bot_le *ᵥ u)
  rw [← mulVec_smul, ← hv, mulVec_mulVec, across, S.comp]

theorem killed {a : P} (ha : a ≠ ⊤) :
    (F.diagram S A).complex.Killed (F.scalar S A a) := by
  apply (F.diagram S A).contracted (m := fun b => b ⊓ a)
    (fun _ _ h => inf_le_inf_right _ h) (fun _ => inf_le_left) _ (F.clears S A a)
  exact fun b h => ha (top_unique (h ▸ (inf_le_right : b ⊓ a ≤ a)))

end Flats

end MatroidTests

end
end CommutingLifts
