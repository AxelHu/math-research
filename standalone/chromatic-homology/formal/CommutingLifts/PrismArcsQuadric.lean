module
public import CommutingLifts.PrismArcsFour

/-!
# The two matrix coefficients of the quadric factorization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

/-- The positive differential is M and the negative differential is its adjugate. -/
def diff : Bool → R × R → R × R
  | true, (g,h) => (-p.y * g + (p.x + p.A) * h,p.x * g + p.V * h)
  | false, (g,h) => (p.V * g - (p.x + p.A) * h,-p.x * g - p.y * h)

def colX : Bool → R × R → R × R
  | true, (a,b) => (b,a+b)
  | false, (a,b) => (a-b,-a)

def colY : Bool → R × R → R × R
  | true, (a,b) => (-a,b)
  | false, (a,b) => (a,-b)

variable (i : Bool)

theorem adjoint (z : R × R) : p.diff (!i) (p.diff i z) = 0 := by
  rcases z with ⟨a,b⟩
  cases i <;> ext <;> simp only [diff,Bool.not_true,Bool.not_false,Prod.fst_zero,Prod.snd_zero,V]
  · linear_combination -a * p.quad
  · linear_combination -b * p.quad
  · linear_combination -a * p.quad
  · linear_combination -b * p.quad

theorem diff_zero : p.diff i 0 = 0 := by cases i <;> simp [diff]

theorem colX_inv (z : R × R) : colX (!i) (colX i z) = -z := by
  rcases z with ⟨a,b⟩
  cases i <;> ext <;> simp [colX]
  abel

theorem colY_inv (z : R × R) : colY (!i) (colY i z) = -z := by
  rcases z with ⟨a,b⟩
  cases i <;> ext <;> simp [colY]

theorem colX_neg (z : R × R) : colX i (-z) = -colX i z := by
  rcases z with ⟨a,b⟩
  cases i <;> ext <;> simp [colX] <;> abel

theorem colY_neg (z : R × R) : colY i (-z) = -colY i z := by
  rcases z with ⟨a,b⟩
  cases i <;> ext <;> simp [colY]

variable (S : Type*) [CommRing S] [Algebra S R]

def differential : R × R →ₗ[S] R × R where
  toFun := p.diff i
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases i <;> ext <;> simp [diff] <;> ring
  map_smul' := by
    rintro r ⟨a,b⟩
    cases i <;> ext <;> simp [diff,Algebra.smul_def] <;> ring

def homology : Cell S (R × R) :=
  ⟨(p.differential i S).ker,(p.differential (!i) S).range⟩

theorem hom_hi (z) : z ∈ (p.homology i S).hi ↔ p.diff i z = 0 := Iff.rfl
theorem hom_lo (z) : z ∈ (p.homology i S).lo ↔ ∃ w, p.diff (!i) w = z := Iff.rfl

def parts (a : p.Step × p.Step) : (R × R) × (R × R) × R × R :=
  ((a.1.f,a.2.f),(a.1.g,a.2.g),(a.1.h,a.2.h))

def join (f g h : R × R) : p.Step × p.Step :=
  (⟨f.1,g.1,h.1⟩,⟨f.2,g.2,h.2⟩)

@[simp] theorem join_parts (z : p.Step × p.Step) :
    p.join (p.parts z).1 (p.parts z).2.1 (p.parts z).2.2 = z := rfl

@[simp] theorem parts_join (f g h : R × R) : p.parts (p.join f g h) = (f,g,h) := rfl

theorem step_diff (f g h : R × R) :
    p.up.diff i (p.join f g h) = p.join (p.diff i f)
      (colX i (f + p.diff (!i) (colX i g)))
      (colY i (f + p.diff (!i) (colY i h))) := by
  cases i <;> ext <;>
    simp only [diff,join,U,V,colX,colY,Bool.not_true,Bool.not_false,
      Step.add_f,Step.add_g,Step.add_h,
      Step.neg_f,Step.neg_g,Step.neg_h,Step.sub_f,Step.sub_g,Step.sub_h,
      neg_mul,add_mul,p.up_x,p.up_y,up_A,up_B,inc_mul] <;> ring

end Board

end PrismArcs

end
end CommutingLifts
