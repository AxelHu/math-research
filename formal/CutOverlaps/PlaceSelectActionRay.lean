import CutOverlaps.PlaceSelectComplexFinal

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

def ray (x : ℂ) : Vec := ![x,1]
def den (M : Mat) (x : ℂ) : ℂ := M 1 0*x + M 1 1
def num (M : Mat) (x : ℂ) : ℂ := M 0 0*x + M 0 1

/-- The image of a finite projective point is finite. We require
its denominator to be nonzero and do not assign a value at a pole. -/
def Sends (M : Mat) (x y : ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ M.mulVec (ray x) = c • ray y

variable {M N : Mat} {x y z a b : ℂ}

theorem ray_ne (x : ℂ) : ray x ≠ 0 := by
  intro h
  have z := congrFun h 1
  simp [ray] at z

theorem ray_eq (h : ray x = a • ray y) : x = y := by
  have e := congrFun h 1
  simp [ray] at e
  simpa [ray,e.symm] using congrFun h 0

theorem sends_iff : Sends M x y ↔ den M x ≠ 0 ∧ num M x = den M x*y := by
  constructor
  · rintro ⟨c,n,h⟩
    have e : den M x = c := by simpa [den,vecEntry,ray] using congrFun h 1
    exact ⟨e ▸ n,by rw [e]; simpa [num,vecEntry,ray] using congrFun h 0⟩
  rintro ⟨n,e⟩
  refine ⟨_,n,?_⟩
  funext i
  fin_cases i
  · simpa [vecEntry,ray,num] using e
  simp [vecEntry,ray,den]

theorem Sends.point (s : Sends M x y) : num M x / den M x = y := by
  obtain ⟨n,e⟩ := sends_iff.mp s
  rw [e,mul_div_cancel_left₀ _ n]

theorem Sends.unique (s : Sends M x y) (t : Sends M x z) : y = z :=
  s.point.symm.trans t.point

theorem Sends.mul (u : Sends M y z) (v : Sends N x y) : Sends (M*N) x z := by
  obtain ⟨a,f,h⟩ := u
  obtain ⟨b,g,k⟩ := v
  exact ⟨b*a,mul_ne_zero g f,by rw [←mulVec_mulVec,k,mulVec_smul,h,smul_smul]⟩

theorem Sends.eigen (u : Sends M x x) : M.mulVec (ray x) = den M x • ray x := by
  obtain ⟨a,_,h⟩ := u
  have e : den M x = a := by simpa [den,vecEntry,ray] using congrFun h 1
  rw [e,h]

theorem Sends.one (x : ℂ) : Sends 1 x x :=
  ⟨1,one_ne_zero,by rw [one_mulVec,one_smul]⟩

end Projective

end CutOverlaps.PlaceSelect
