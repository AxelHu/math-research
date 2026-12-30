module
public import CommutingLifts.CumulantsCutDual

/-!
# Projections to single internal degrees of polynomial covectors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Degree
open Finset MvPolynomial Coordinate
open scoped Classical
variable {K I : Type*} [CommRing K] [Fintype I] {s d : ℕ}

/-- Projection to covectors of internal degree q-p. -/
def sectionForm (w : I → ℕ) (p q : ℕ) (f : Module.Dual (Pol K s) (I → Pol K s)) :
    Module.Dual (Pol K s) (I → Pol K s) :=
  ∑ j, slice p (w j+q) (f (Pi.single j 1)) • LinearMap.proj j

def Pure (w : I → ℕ) (d : ℕ) (x : I → Pol K s) : Prop :=
  ∀ i, slice (w i) d (x i) = x i

omit [Fintype I] in
theorem pure_single (w : I → ℕ) (j : I) :
    Pure (s := s) (K := K) w (w j) (Pi.single j 1) := by
  intro i
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same,project (isHomogeneous_one _ _),add_zero,ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne h,map_zero]

theorem expansion (x : I → Pol K s) : ∑ j, x j • Pi.single j (1 : Pol K s) = x := by
  simp only [← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single]

theorem on_pure {w : I → ℕ} (p q : ℕ) (f : Module.Dual (Pol K s) (I → Pol K s))
    {x : I → Pol K s} (hx : Pure w d x) :
    sectionForm w p q f x = slice p (d+q) (f x) := by
  have he : f x = ∑ j, x j * f (Pi.single j 1) := by
    conv => lhs; rw [← expansion x,map_sum]
    exact sum_congr rfl (fun i _ => map_smul f _ _)
  rw [he,map_sum,sectionForm,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,mul_comm]
  by_cases hi : w i ≤ d
  · have hh : (x i).IsHomogeneous (d-w i) := by
      rw [← hx i,slice,ite_eq_left hi]
      exact homogeneousComponent_isHomogeneous _ _
    rw [times hh]
    have e₁ : p + (d-w i) = (d-w i)+p := by omega
    have e₂ : d+q = (d-w i)+(w i+q) := by omega
    rw [e₁,e₂,offset]
  · have hh := hx i
    rw [slice,ite_eq_right hi,LinearMap.zero_apply] at hh
    rw [← hh,zero_mul,zero_mul,map_zero]

theorem section_single (w : I → ℕ) (p q : ℕ) (f : Module.Dual (Pol K s) (I → Pol K s))
    (j : I) : sectionForm w p q f (Pi.single j 1) = slice p (w j+q) (f (Pi.single j 1)) :=
  on_pure _ _ _ (pure_single w j)

theorem section_twice (w : I → ℕ) (p q : ℕ) (f : Module.Dual (Pol K s) (I → Pol K s)) :
    sectionForm w p q (sectionForm w p q f) = sectionForm w p q f := by
  conv => lhs; rw [sectionForm]
  simp only [section_single,twice]
  rfl

theorem section_ideal (N k : ℕ) {r : Pol K s} (hr : r ∈ PowerBox.zone N K s k) (a b : ℕ) :
    slice a b r ∈ PowerBox.zone N K s k := by
  intro m hm
  rw [slice]
  split
  · rw [coeff_homogeneousComponent,hr _ hm,ite_self]
  · rfl

end Degree

end Cumulants

end
end CommutingLifts
