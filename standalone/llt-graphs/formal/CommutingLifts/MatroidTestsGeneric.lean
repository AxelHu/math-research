module
public import CommutingLifts.CumulantsTop
public import CommutingLifts.CumulantsDegree
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Simultaneous generic differences on labelled stars
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions MvPolynomial Matrix

namespace Parameters

variable {s d : ℕ} {K : Type*} [Field K]

/-- A union of stars, with one source per edge and all targets outside the sources. -/
abbrev Stars (s d : ℕ) := {f : (Fin d → Clr s) × (Fin d → Clr s) //
  Function.Injective f.1 ∧ ∀ i j, f.1 i ≠ f.2 j}

def minor (y : Clr s × Fin d → K) (a : Stars s d) : Matrix (Fin d) (Fin d) K :=
  .of fun i j => y (a.val.1 i, j) - y (a.val.2 i, j)

def universal (K : Type*) [Field K] (a : Stars s d) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Clr s × Fin d) K) :=
  .of fun i j => X (a.val.1 i, j) - X (a.val.2 i, j)

theorem specialize (y : Clr s × Fin d → K) (a : Stars s d) :
    eval y (universal K a).det = (minor y a).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change eval y (X (a.val.1 i, j) - X (a.val.2 i, j)) = _
  simp [minor]

theorem nonzero (K : Type*) [Field K] (a : Stars s d) : (universal K a).det ≠ 0 := by
  let y : Clr s × Fin d → K := fun v => if a.val.1 v.2 = v.1 then 1 else 0
  have hid : minor y a = 1 := by
    ext i j
    simp only [minor, of_apply, y, Matrix.one_apply, ite_eq_right (a.prop.2 j i), sub_zero]
    exact if_congr (a.prop.1.eq_iff.trans eq_comm) rfl rfl
  intro h
  have he := specialize y a
  rw [h, map_zero, hid, det_one] at he
  exact zero_ne_one he

def separate (K : Type*) [Field K] (t : Fin d) (e : Clr s × Clr s) :
    MvPolynomial (Clr s × Fin d) K :=
  if e.1 = e.2 then 1 else X (e.1,t) - X (e.2,t)

theorem separate_ne (K : Type*) [Field K] (t : Fin d) (e : Clr s × Clr s) :
    separate K t e ≠ 0 := by
  unfold separate
  split
  · exact one_ne_zero
  · rename_i h
    apply sub_ne_zero.mpr
    exact fun he => h (congrArg Prod.fst (MvPolynomial.X_injective he))

theorem generic (K : Type*) [Field K] [Infinite K] (s : ℕ) (t : Fin d) :
    ∃ y : Clr s × Fin d → K, (∀ a, (minor y a).det ≠ 0) ∧
      Function.Injective (fun i => y (i,t)) := by
  let H := (∏ a : Stars s d, (universal K a).det) *
    ∏ e : Clr s × Clr s, separate K t e
  have hn : H ≠ 0 := mul_ne_zero
    (prod_ne_zero_iff.mpr fun a _ => nonzero K a)
    (prod_ne_zero_iff.mpr fun e _ => separate_ne K t e)
  obtain ⟨y, hy⟩ : ∃ y, eval y H ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun y => by rw [h, map_zero])
  simp only [H, map_mul, map_prod, specialize, mul_ne_zero_iff, prod_ne_zero_iff] at hy
  refine ⟨y, fun a => hy.1 a (mem_univ a), ?_⟩
  intro i j hij
  by_contra hn
  have he := hy.2 (i,j) (mem_univ _)
  rw [separate, ite_eq_right hn, map_sub, eval_X, eval_X] at he
  exact he (sub_eq_zero.mpr hij)

end Parameters

end MatroidTests

end
end CommutingLifts
