module
public import CommutingLifts.ModularDefectExcess
public import CommutingLifts.CumulantsYoung

/-!
# Natural transformations of stocks in homogeneous spline coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V K L M N : Type*} [Field K] [LinearOrder V] [Fintype V]
    [LinearOrder L] [Fintype L] [LinearOrder M] [Fintype M] [LinearOrder N] [Fintype N]
    {A : Stock V L} {B : Stock V M} {D : Stock V N}
    {P : Matrix B.Word A.Word K} {Q : Matrix D.Word B.Word K}
    {W : Board V}

namespace Lift

variable (F : Frame (W.spl A K) (W.deg A)) (G : Frame (W.spl B K) (W.deg B))

omit [LinearOrder L] [LinearOrder M] [Fintype M] in
theorem natural (h : A.Natural B P) {v : A.Word → Pol V K} (hv : v ∈ W.spl A K) :
    Stock.actOn (A := A) (B := B) P v ∈ W.spl B K := by
  rw [test] at hv ⊢
  intro i j hij w
  rw [h.move, Stock.acted, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro u _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (hv i j hij u) _

theorem lift (h : A.Natural B P) :
    ∃ T : Matrix B.Word A.Word (Pol V K), graded (W.deg A) (W.deg B) 0 T ∧
      ∀ v, G.F *ᵥ T *ᵥ v = P.map C *ᵥ F.F *ᵥ v := by
  choose g hg using fun j => (G.image _).mp (natural h (F.col j))
  let T : Matrix B.Word A.Word (Pol V K) := Matrix.of fun i j => g j i
  have e : G.F * T = P.map C * F.F :=
    Matrix.ext fun i j => congrFun (hg j) i
  refine ⟨T,?_,fun v => by rw [mulVec_mulVec,e,mulVec_mulVec]⟩
  intro i j
  rw [add_zero]
  apply Cumulants.Degree.coordinates G.degree G.regular (n := W.deg A j) (x := g j) _ i
  intro w
  rw [hg j,Stock.acted]
  apply IsHomogeneous.sum
  intro u _
  exact IsHomogeneous.C_mul (F.degree u j) (P w u)

def shift (h : A.Natural B P) := (lift F G h).choose

theorem step (h : A.Natural B P) (v : A.Word → Pol V K) :
    G.F *ᵥ shift F G h *ᵥ v = P.map C *ᵥ F.F *ᵥ v :=
  (lift F G h).choose_spec.2 v

def atFiber (z : V → K) (h : A.Natural B P) := fiber z (shift F G h)

theorem cutoff (z : V → K) (h : A.Natural B P) (k : ℕ) :
    (window K (W.deg A) k).map (atFiber F G z h) ≤ window K (W.deg B) k :=
  (lift F G h).choose_spec.1.map z k

theorem value (z : V → K) (h : A.Natural B P) (v : A.Word → Pol V K) :
    atFiber F G z h (valAt z v) = valAt z (shift F G h *ᵥ v) :=
  (valAt_mulVec _ _ _).symm

end Lift

end Board

end ModularDefect

end
end CommutingLifts
