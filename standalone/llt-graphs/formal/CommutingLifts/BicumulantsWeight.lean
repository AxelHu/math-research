module
public import CommutingLifts.BicumulantsCover

/-!
# Bidegrees and simultaneous invariants of diagonal rotations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open MvPolynomial

/-- One variable per color except the two anchors. True denotes the horizontal axis. -/
structure Scale (s : ℕ) where
  axis : Fin s → Bool
  order : Fin s → ℕ
  pos : ∀ i, 0 < order i

abbrev Bi := ℕ × ℕ

def total (d : Bi) := d.1 + d.2

@[simp] theorem total_add (a b : Bi) : total (a + b) = total a + total b := by
  simp only [total,Prod.fst_add,Prod.snd_add]
  omega

namespace Scale
variable {s : ℕ} (A : Scale s)

def mass (m : Fin s →₀ ℕ) : Bi :=
  (∑ i, if A.axis i then m i else 0, ∑ i, if A.axis i then 0 else m i)

@[simp] theorem mass_zero : A.mass 0 = 0 := by simp [mass]

theorem mass_add (m n : Fin s →₀ ℕ) : A.mass (m+n) = A.mass m + A.mass n := by
  simp [mass,ite_add_ite,← sum_add_distrib,Prod.mk_add_mk]

theorem total_mass (m : Fin s →₀ ℕ) : total (A.mass m) = m.degree := by
  rw [Finsupp.degree_eq_sum,total,mass]
  change (∑ i, if A.axis i then m i else 0) + (∑ i, if A.axis i then 0 else m i) = _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

def fixed (m : Fin s →₀ ℕ) : Prop := ∀ i, A.order i ∣ m i

def fits (a b : Bi) (m : Fin s →₀ ℕ) : Prop :=
  A.fixed m ∧ a + A.mass m = b

theorem cancel {a b : Bi} {m : Fin s →₀ ℕ} (h : A.fits a b m) (d : Bi) (n : Fin s →₀ ℕ) :
    A.fits a d (m+n) ↔ A.fits b d n := by
  obtain ⟨h,rfl⟩ := h
  simp only [fits,A.mass_add,add_assoc]
  exact and_congr (forall_congr' fun i => by
    rw [add_apply,← Nat.dvd_add_iff_right (h i)]) Iff.rfl

abbrev Mon (a b : Bi) := {m : Fin s →₀ ℕ // A.fits a b m}

instance monType (a b : Bi) : Fintype (A.Mon a b) := by
  have h : {m | A.fits a b m}.Finite := (Finsupp.finite_of_degree_le (total b)).subset (by
    intro m hm
    have he := congrArg total (show A.fits a b m from hm).2
    rw [total_add, total_mass] at he
    change m.degree ≤ total b
    omega)
  exact h.fintype

variable {K : Type*} [CommRing K] {a b : Bi}

def Balanced (a b : Bi) (r : MvPolynomial (Fin s) K) : Prop :=
  ∀ m, r.coeff m ≠ 0 → A.fits a b m
variable {n : Bi}
def build (a n : Bi) : (A.Mon a n → K) →ₗ[K] MvPolynomial (Fin s) K :=
  ∑ m : A.Mon a n, (monomial m.val).comp (LinearMap.proj m)

def pick (a n : Bi) : MvPolynomial (Fin s) K →ₗ[K] (A.Mon a n → K) :=
  LinearMap.pi fun m => lcoeff K m.val

theorem coeff_build (x : A.Mon a n → K) (m : Fin s →₀ ℕ) :
    (A.build a n x).coeff m = if h : A.fits a n m then x ⟨m,h⟩ else 0 := by
  simp only [build, LinearMap.sum_apply, LinearMap.comp_apply,LinearMap.proj_apply,
    coeff_sum,coeff_monomial]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem (⟨m,h⟩ : A.Mon a n) (mem_univ _)]
    · simp
    · intro u _ hn
      have he : u.val ≠ m := fun h' => hn (Subtype.ext h')
      simp [he.symm]
  · rename_i h
    apply Finset.sum_eq_zero
    intro u _
    have he : u.val ≠ m := by rintro rfl; exact h u.property
    simp [he.symm]

theorem roundtrip (x : A.Mon a n → K) : A.pick a n (A.build a n x) = x := by
  funext m
  change (A.build a n x).coeff m.val = x m
  rw [A.coeff_build, dite_eq_left m.property]

def clip (a n : Bi) : MvPolynomial (Fin s) K →ₗ[K] MvPolynomial (Fin s) K :=
  (A.build a n).comp (A.pick a n)

theorem coeff_clip (a n : Bi) (r : MvPolynomial (Fin s) K) (m : Fin s →₀ ℕ) :
    (A.clip a n r).coeff m = if A.fits a n m then r.coeff m else 0 := by
  rw [clip,LinearMap.comp_apply,A.coeff_build]
  split <;> rfl

theorem move {r : MvPolynomial (Fin s) K} (h : A.Balanced a b r)
    (d : Bi) (x : MvPolynomial (Fin s) K) :
    A.clip a d (r*x) = r * A.clip b d x := by
  ext m
  rw [A.coeff_clip,coeff_mul,coeff_mul]
  conv_lhs =>
    arg 3
    rw [← Finset.sum_const_zero (s := antidiagonal m)]
  rw [← Finset.sum_ite_irrel]
  refine sum_congr rfl fun y hy => ?_
  rw [A.coeff_clip]
  by_cases hr : r.coeff y.1 = 0
  · simp [hr]
  · rw [← mem_antidiagonal.mp hy, A.cancel (h _ hr),mul_ite,mul_zero]

end Scale

end Bicumulants

end
end CommutingLifts
