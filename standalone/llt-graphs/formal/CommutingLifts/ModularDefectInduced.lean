module
public import CommutingLifts.ModularDefectFunctor

/-!
# Natural maps on the quotient measuring the modular defect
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

namespace Trial

variable {a b j : V} (S : Trial K W a b j) (k : ℕ)

def middleMap (h : A.Natural B P) :=
  Lift.atFiber (S.G A) (S.G B) (point K a b j) h

theorem natural_up (h : A.Natural B P) (v : A.Word → K) :
    S.middleMap h ((S.firstStep A).up v) =
      (S.firstStep B).up (Lift.atFiber (S.F A) (S.F B) (point K a b j) h v) :=
  Lift.square (S.F A) (S.F B) (point K a b j) (S.G A) (S.G B)
    h (S.B A).up (S.B B).up (root K b j) (S.B A).up_eq (S.B B).up_eq v

theorem natural_down (h : A.Natural B P) (v : A.Word → K) :
    S.middleMap h ((S.lastStep A).back v) =
      (S.lastStep B).back (Lift.atFiber (S.H A) (S.H B) (point K a b j) h v) := by
  exact Lift.square (S.H A) (S.H B) (point K a b j) (S.G A) (S.G B)
    h (S.D A).down (S.D B).down 1 (fun v => by rw [(S.D A).down_eq,one_smul])
    (fun v => by rw [(S.D B).down_eq,one_smul]) v

theorem sends (h : A.Natural B P) :
    S.boundaries A k ≤ (S.boundaries B k).comap (S.middleMap h) := by
  apply sup_le
  · rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_comap,S.natural_up]
    apply Submodule.mem_sup_left
    exact ⟨_,Lift.cutoff (S.F A) (S.F B) (point K a b j) h k ⟨_,hv,rfl⟩,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_comap,S.natural_down]
    apply Submodule.mem_sup_right
    exact ⟨_,Lift.cutoff (S.H A) (S.H B) (point K a b j) h (k+1) ⟨_,hv,rfl⟩,rfl⟩

def induced (h : A.Natural B P) : S.excess A k →ₗ[K] S.excess B k :=
  ((S.boundaries A k).mapQ (S.boundaries B k) (S.middleMap h)
    (S.sends k h)).restrict (p := S.excess A k) (q := S.excess B k) (by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨_, Lift.cutoff (S.G A) (S.G B) (point K a b j) h (k+1) ⟨_,hv,rfl⟩,rfl⟩)

theorem induced_value (h : A.Natural B P) (u : S.excess A k)
    {v : A.Word → K} (e : (S.boundaries A k).mkQ v = u.val) :
    (S.induced k h u).val = (S.boundaries B k).mkQ (S.middleMap h v) := by
  change (S.boundaries A k).mapQ (S.boundaries B k) (S.middleMap h)
    (S.sends k h) u.val = _
  rw [← e]
  rfl

end Trial

end Board

end ModularDefect

end
end CommutingLifts
