import PeakFlat.IndependentSignedTests

/-! Independent copy paths are equivalently one synchronized
path in the product-state chain. This makes conditioning at the
block boundaries an ordinary finite-kernel recursion. -/
noncomputable section
namespace PeakFlat.SynchronousClockPaths
open Finset
open PeakFlat.FiniteClockPaths PeakFlat.IndependentSignedTests
variable {S E : Type*} {m : ℕ}

def jointP (p : S→E→ℝ) (s : Fin m→S) (e : Fin m→E) : ℝ := ∏ a,p (s a) (e a)

def jointNext (next : S→E→S) (s : Fin m→S) (e : Fin m→E) : Fin m→S :=
  fun a=>next (s a) (e a)

def jointL (L : ℕ→S→E→ℂ) (t : ℕ) (s : Fin m→S) (e : Fin m→E) : ℂ :=
  ∏ a,L t (s a) (e a)

theorem jointP_nonneg (p : S→E→ℝ) (hp : ∀ s e,0≤p s e) (s : Fin m→S) (e : Fin m→E) :
    0≤jointP p s e := Finset.prod_nonneg (fun _ _=>hp _ _)

theorem jointP_sum_one [Fintype E] (p : S→E→ℝ) (hp : ∀ s,∑ e,p s e=1) (s : Fin m→S) :
    ∑ e,jointP p s e=1 := by
  classical
  unfold jointP
  rw [←Fintype.prod_sum (f:=fun a e=>p (s a) e)]
  simp only [hp,Finset.prod_const_one]

theorem jointL_norm (L : ℕ→S→E→ℂ) (hL : ∀ t s e,‖L t s e‖=1)
    (t : ℕ) (s : Fin m→S) (e : Fin m→E) :
    ‖jointL L t s e‖=1 := by simp only [jointL,norm_prod,hL,Finset.prod_const_one]

theorem joint_pathProduct {M : Type*} [CommMonoid M] (next : S→E→S) (L : ℕ→S→E→M)
    (t N : ℕ) (s : Fin m→S) (w : Fin N→Fin m→E) :
    pathProduct (jointNext next) (fun i u e=>∏ a,L i (u a) (e a)) t N s w =
      ∏ a,pathProduct next L t N (s a) (fun j=>w j a) := by
  induction N generalizing t s with
  | zero => simp only [pathProduct,Finset.prod_const_one]
  | succ N ih =>
    rw [pathProduct,ih]
    simp only [pathProduct,jointNext,Finset.prod_mul_distrib]

theorem joint_weight_product (p : S→E→ℝ) (next : S→E→S)
    (N : ℕ) (s : Fin m→S) (w : Fin N→Fin m→E) :
    weight (jointP p) (jointNext next) N s w=
      ∏ a,weight p next N (s a) (fun j=>w j a) :=
  joint_pathProduct next (fun _=>p) 0 N s w

theorem joint_phase_product (next : S→E→S) (L : ℕ→S→E→ℂ)
    (t N : ℕ) (s : Fin m→S) (w : Fin N→Fin m→E) :
    pathProduct (jointNext next) (jointL L) t N s w=
      ∏ a,pathProduct next L t N (s a) (fun j=>w j a) :=
  joint_pathProduct next L t N s w

theorem jointTestMoment_sync [Fintype E] {q : ℕ} (p : S→E→ℝ) (next : S→E→S) (L : Fin q→ℕ→S→E→ℂ)
    (m N : ℕ) (s : S) (α : ℝ) :
    jointTestMoment p next L m N s α=
      ∑ w : Fin N→Fin m→E,weight (jointP p) (jointNext next) N (fun _=>s) w*
        (∏ j,(1+α*(pathProduct (jointNext next) (jointL (L j)) 0 N (fun _=>s) w).re)) := by
  classical
  let e := Equiv.piComm (fun (_ : Fin N) (_ : Fin m)=>E)
  let f (W : Fin m→Fin N→E) := jointWeight p next m N s W*
    (∏ j,(1+α*(jointPhase next L m N s W j).re))
  have H := e.sum_comp f
  change (∑ w : Fin N→Fin m→E,f (fun a j=>w j a))=jointTestMoment p next L m N s α at H
  rw [←H]
  refine sum_congr rfl (fun w _=>?_ )
  simp only [f,joint_weight_product,joint_phase_product,jointWeight,jointPhase]

#print axioms jointTestMoment_sync
end PeakFlat.SynchronousClockPaths
