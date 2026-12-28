module
public import CommutingLifts.ModularDefectFactor

/-!
# Free graded images and the matrices between nested images
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open MvPolynomial Matrix Cumulants.Degree

variable {K I σ V : Type*} [Field K] [Fintype I]
    {x : Pol σ K} {a b : I → ℕ}

abbrev Space (σ K V : Type*) [Field K] := Submodule (Pol σ K) (V → Pol σ K)

/-- A homogeneous matrix of independent columns generating the specified module. -/
structure Frame (M : Space σ K V) (a : I → ℕ) where
  F : Matrix V I (Pol σ K)
  regular : Function.Injective F.mulVec
  degree : Graded 0 a F
  image : ∀ v, v ∈ M ↔ ∃ w, F *ᵥ w = v

variable {M N : Space σ K V}

namespace Frame

variable (F : Frame M a) (G : Frame N b)

theorem contains (v : I → Pol σ K) : F.F *ᵥ v ∈ M := (F.image _).mpr ⟨v,rfl⟩

theorem col (i : I) : F.F.col i ∈ M := by
  simpa only [mulVec_single, MulOpposite.op_one, one_smul] using
    F.contains (Pi.single i 1)

theorem transport (r : Pol σ K) (s : ℕ) (hr : r.IsHomogeneous s)
    (h : ∀ v ∈ M, r • v ∈ N) :
    ∃ B : Matrix I I (Pol σ K), graded a b s B ∧
      ∀ v, G.F *ᵥ B *ᵥ v = r • F.F *ᵥ v := by
  choose w hw using (fun j => (G.image _).mp (h _ (F.col j)))
  let B : Matrix I I (Pol σ K) := Matrix.of fun i j => w j i
  have e : G.F * B = r • F.F := by
    apply Matrix.ext
    intro i j
    exact congrFun (hw j) i
  refine ⟨B, ?_, fun v => by rw [mulVec_mulVec,e,smul_mulVec]⟩
  intro i j
  apply coordinates G.degree G.regular (n := a j + s) (x := w j) _ i
  intro k
  rw [hw j,Pi.smul_apply,smul_eq_mul]
  rw [zero_add,add_comm (a j)]
  have H := F.degree k j
  rw [zero_add] at H
  exact hr.mul H

/-- Inclusion and multiplication by a coordinate supply both factors.
The factorizations are identities on the full polynomial modules. -/
structure Between (F : Frame M a) (G : Frame N b) (x : Pol σ K) where
  down : Matrix I I (Pol σ K)
  up : Matrix I I (Pol σ K)
  down_degree : graded b a 0 down
  up_degree : graded a b 1 up
  down_eq : ∀ v, F.F *ᵥ down *ᵥ v = G.F *ᵥ v
  up_eq : ∀ v, G.F *ᵥ up *ᵥ v = x • F.F *ᵥ v

def between (hx : x.IsHomogeneous 1) (hle : N ≤ M) (h : ∀ v ∈ M, x • v ∈ N) :
    Between F G x := by
  let u := F.transport G x 1 hx h
  let d := G.transport F 1 0 (isHomogeneous_one _ _)
    (fun _ hv => by rw [one_smul]; exact hle hv)
  exact ⟨d.choose,u.choose,d.choose_spec.1,u.choose_spec.1,
    fun v => by rw [d.choose_spec.2, one_smul],u.choose_spec.2⟩

namespace Between

variable {F G} (B : Between F G x)

theorem inner : Factors B.down B.up x := by
  intro v
  apply F.regular
  rw [B.down_eq,B.up_eq,mulVec_smul]

theorem outer : Factors B.up B.down x := by
  intro v
  apply G.regular
  rw [B.up_eq,B.down_eq,mulVec_smul]

def step {z : σ → K} {t : σ} (hz : eval z x = 0) (ht : pderiv t x = 1) :
    Step K a b := atPoint B.down_degree B.up_degree B.inner B.outer hz ht

end Between

end Frame

end ModularDefect

end
end CommutingLifts
