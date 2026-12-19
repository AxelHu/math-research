import MovingExceptions.MonomialSystems
import MovingExceptions.ProductBlocks

/-! The full coefficient space of quadratics in four variables.
The first ten coordinates are precisely the polynomials independent
of x₄. All three mixed terms and both pure powers involving
x₄ are included in the remaining block. -/
noncomputable section
namespace MovingExceptions.Fixed.Quadratic
open Module Set MeasureTheory
open scoped ENNReal

abbrev Term := Fin 10 ⊕ Fin 5
abbrev Coeff := Term → ℝ

def exponents : Term → Fin 4 → Fin 3
  | .inl i => ![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![2,0,0,0],
      ![0,2,0,0],![0,0,2,0],![1,1,0,0],![1,0,1,0],![0,1,1,0]] i
  | .inr i => ![![0,0,0,1],![0,0,0,2],![1,0,0,1],![0,1,0,1],![0,0,1,1]] i

theorem polynomial_basis :
    LinearIndependent ℝ (mon exponents) ∧
    ∀ e : Fin 4 → Fin 3, (∑ i, (e i).val) ≤ 2 ↔ ∃ a, ∀ i, exponents a i = e i := by
  refine ⟨mon_independent _ ?_,?_⟩
  · have h : ∀ a b : Term, (∀ i, exponents a i = exponents b i) → a = b := by
      decide +kernel
    exact fun a b he => h a b (congrFun he)
  · decide +kernel

def evaluate : Coeff →ₗ[ℝ] ((Fin 4 → ℝ) → ℝ) where
  toFun a x := ∑ j, a j * mon exponents j x
  map_add' a b := by
    funext x
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext x
    simp [mul_add,Finset.mul_sum,mul_assoc]

def last : Coeff →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun a i := a (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimensions : finrank ℝ Coeff = 15 ∧ finrank ℝ last.ker = 10 := by
  have hs : Function.Surjective last := fun b => ⟨Sum.elim 0 b,rfl⟩
  have ha := last.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at ha
  have hn : finrank ℝ Coeff = 15 := by simp [Coeff,Term]
  have h5 : finrank ℝ (Fin 5 → ℝ) = 5 := by simp
  exact ⟨hn,by omega⟩

def project (x : Fin 4 → ℝ) (i : Fin 3) := x i.castSucc
def liftPoint (z : Fin 3 → ℝ) : Fin 4 → ℝ := ![z 0,z 1,z 2,0]

theorem ignore_last (a : last.ker) (x : Fin 4 → ℝ) :
    evaluate a.val (liftPoint (project x)) = evaluate a.val x := by
  have he (i : Fin 5) : a.val (.inr i) = 0 :=
    congrFun (show last a.val = 0 from a.property) i
  change (∑ j, a.val j * mon exponents j (liftPoint (project x))) =
    ∑ j, a.val j * mon exponents j x
  apply Finset.sum_congr rfl
  rintro (i|i) _
  · have h0 : exponents (.inl i) 3 = 0 := by fin_cases i <;> rfl
    simp [mon,Fin.prod_univ_four,liftPoint,project,h0]
  · simp [he]

theorem smooth (a : last.ker) :
    ContDiff ℝ 1 (fun z => evaluate a.val (liftPoint z)) := by
  change ContDiff ℝ 1 (fun z => ∑ j, a.val j * mon exponents j (liftPoint z))
  have hl : ContDiff ℝ 1 liftPoint := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [liftPoint] <;> fun_prop
  unfold mon
  fun_prop

end MovingExceptions.Fixed.Quadratic
