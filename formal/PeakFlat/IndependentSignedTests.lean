import PeakFlat.FiniteClockPaths
import PeakFlat.SignedLocalClock
import PeakFlat.PhaseTestTail

/-! The Riesz-polynomial moments of the genuine finite independent
paths equal a finite sum of powers of signed single-path transfers. -/
noncomputable section
namespace PeakFlat.IndependentSignedTests
open Finset
open PeakFlat.RieszOrthogonality PeakFlat.SignedLocalClock PeakFlat.FiniteClockPaths
  PeakFlat.PhaseTestTail
open scoped ComplexConjugate
variable {S E : Type*} {q : ℕ}

theorem signedValue_prod {J : Type*} (B : Finset J) (z : J→ℂ) (a : Fin 3) :
    signedValue a (∏ j∈B,z j)=∏ j∈B,signedValue a (z j) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp only [prod_empty,signedValue_one]
  | insert j B hj ih => rw [prod_insert hj,prod_insert hj,signedValue_mul,ih]

theorem signedValue_pathProduct (next : S→E→S) (L : ℕ→S→E→ℂ)
    (a : Fin 3) (t N : ℕ) (s : S) (w : Fin N→E) :
    signedValue a (pathProduct next L t N s w)=
      pathProduct next (fun i x e=>signedValue a (L i x e)) t N s w := by
  induction N generalizing t s with
  | zero => simp only [pathProduct,signedValue_one]
  | succ n ih => simp only [pathProduct,signedValue_mul,ih]

theorem signed_test_expansion (z : Fin q→ℂ) (α : ℝ) :
    (∏ j,(1+(α:ℂ)*(↑((z j).re):ℂ)))=
      ∑ σ : Fin q→Fin 3,(∏ j,coefficientLetter (fun _=>1) α σ j)*(∏ j,signedValue (σ j) (z j)) := by
  let f (j : Fin q) (a : Fin 3) :=
    coefficientLetter (fun _=>1) α (fun _=>a) j*signedValue a (z j)
  have hf (j : Fin q) : ∑ a,f j a=1+(α:ℂ)*(↑((z j).re):ℂ) := by
    rw [Fin.sum_univ_three]
    simp only [f,coefficientLetter,signedValue,show (1:Fin 3)≠0 by decide,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false,if_true,map_one,mul_one]
    have H : z j+conj (z j)=(2:ℂ)*(↑((z j).re):ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re]
        ring
      · simp [Complex.mul_im]
    push_cast
    calc
      _=1+(α:ℂ)/2*(z j+conj (z j)) := by ring
      _=_ := by rw [H]; ring
  simp_rw [←hf]
  rw [Fintype.prod_sum]
  refine sum_congr rfl (fun σ _=>?_ )
  simp only [f,Finset.prod_mul_distrib]
  rfl

variable [Fintype E]

def singleSignedMoment (p : S→E→ℝ) (next : S→E→S) (L : Fin q→ℕ→S→E→ℂ)
    (N : ℕ) (s : S) (σ : Fin q→Fin 3) :=
  ∑ w : Fin N→E,(weight p next N s w:ℂ)*
    pathProduct next (fun t x e=>∏ j,signedValue (σ j) (L j t x e)) 0 N s w

def jointWeight (p : S→E→ℝ) (next : S→E→S) (m N : ℕ) (s : S) (W : Fin m→Fin N→E) : ℝ :=
  ∏ a,weight p next N s (W a)

def jointPhase (next : S→E→S) (L : Fin q→ℕ→S→E→ℂ)
    (m N : ℕ) (s : S) (W : Fin m→Fin N→E) (j : Fin q) :=
  ∏ a,pathProduct next (L j) 0 N s (W a)

def jointTestMoment (p : S→E→ℝ) (next : S→E→S) (L : Fin q→ℕ→S→E→ℂ)
    (m N : ℕ) (s : S) (α : ℝ) : ℝ :=
  ∑ W : Fin m→Fin N→E,jointWeight p next m N s W*
    (∏ j,(1+α*(jointPhase next L m N s W j).re))

theorem independent_signed_moment (p : S→E→ℝ) (next : S→E→S) (L : Fin q→ℕ→S→E→ℂ)
    (m N : ℕ) (s : S) (σ : Fin q→Fin 3) :
    (∑ W : Fin m→Fin N→E,(jointWeight p next m N s W:ℂ)*
      (∏ j,signedValue (σ j) (jointPhase next L m N s W j)))=
      (singleSignedMoment p next L N s σ)^m := by
  classical
  have hR (W : Fin m→Fin N→E) :
      (jointWeight p next m N s W:ℂ)*(∏ j,signedValue (σ j) (jointPhase next L m N s W j)) =
      ∏ a,(weight p next N s (W a):ℂ)*
        pathProduct next (fun t x e=>∏ j,signedValue (σ j) (L j t x e)) 0 N s (W a) := by
    simp only [jointWeight,jointPhase,Complex.ofReal_prod,signedValue_prod]
    rw [Finset.prod_comm]
    simp only [signedValue_pathProduct,←pathProduct_pointwise_prod,Finset.prod_mul_distrib]
  simp_rw [hR]
  let g (w : Fin N→E) := (weight p next N s w:ℂ)*
    pathProduct next (fun t x e=>∏ j,signedValue (σ j) (L j t x e)) 0 N s w
  change (∑ W : Fin m→Fin N→E,∏ a,g (W a))=(∑ w,g w)^m
  rw [←Fintype.prod_sum (f:=fun (_ : Fin m) w=>g w)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem jointTestMoment_expansion (p : S→E→ℝ) (next : S→E→S) (L : Fin q→ℕ→S→E→ℂ)
    (m N : ℕ) (s : S) (α : ℝ) :
    (jointTestMoment p next L m N s α:ℂ)=
      ∑ σ : Fin q→Fin 3,(∏ j,coefficientLetter (fun _=>1) α σ j)*(singleSignedMoment p next L N s σ)^m := by
  classical
  simp only [jointTestMoment,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_add,Complex.ofReal_one]
  simp_rw [signed_test_expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _=>?_ )
  rw [←independent_signed_moment p next L m N s σ,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

#print axioms independent_signed_moment
#print axioms jointTestMoment_expansion
end PeakFlat.IndependentSignedTests
