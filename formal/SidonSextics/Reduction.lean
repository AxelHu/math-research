import SidonSextics.Progression
import SidonSextics.Mean
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Conditional reduction from an integral collision witness to a degree-six Sidon polynomial. -/

noncomputable section
namespace SidonSextics
open Polynomial

def sextic (a b c : ℤ) : ℤ[X] := X^6 + C a * X^3 + C b * X^2 + C c * X

theorem sextic_degree (a b c : ℤ) : (sextic a b c).natDegree = 6 := by
  have h := natDegree_C_mul_X_pow_le c 1
  rw [pow_one] at h
  have h₁ : (X^6 + C a * X^3).natDegree = 6 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_X_pow_le a 3).trans_lt (by decide)
  have h₂ : (X^6 + C a * X^3 + C b * X^2).natDegree = 6 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, h₁]
    rw [h₁]
    exact (natDegree_C_mul_X_pow_le b 2).trans_lt (by decide)
  unfold sextic
  rw [natDegree_add_eq_left_of_natDegree_lt, h₂]
  rw [h₂]
  exact h.trans_lt (by decide)

theorem sextic_tail (a b c : ℤ) :
    ∃ N : ℤ, ∀ i j : ℤ, N ≤ i → i < j → (sextic a b c).eval i < (sextic a b c).eval j := by
  let f : Coeff := ⟨a,b,c⟩
  obtain ⟨N,hN⟩ := exists_int_gt f.start
  refine ⟨N,?_⟩
  intro i j hi hj
  have i' : (N : ℝ) ≤ i := by exact_mod_cast hi
  have j' : (i : ℝ) < j := by exact_mod_cast hj
  have hr := sub_pos.mp (f.increasing (hN.le.trans i') j')
  have ev (x : ℤ) : f.val x = (((sextic a b c).eval x : ℤ) : ℝ) := by
    simp [f,Coeff.val,sextic]
  rw [ev, ev] at hr
  exact_mod_cast hr

/-- This theorem requires the collision witness proved by geometry in the manuscript. -/
theorem from_witness {a b c N : ℤ} {B : MvPolynomial (Fin 4) ℤ}
    (h : CollisionWitness (fun i => (sextic a b c).eval i) N B)
    (hb : diagonal B ≠ 0) :
    ∃ F : ℤ[X], F.natDegree = 6 ∧ StrictMono (fun i : ℕ => F.eval (i : ℤ)) ∧
      Sidon (fun i => F.eval (i : ℤ)) := by
  obtain ⟨T,hT⟩ := sextic_tail a b c
  obtain ⟨R,hR⟩ := (finite_setOf_isRoot hb).bddAbove
  let A := max N (max T (R+1))
  have na : N ≤ A := le_max_left _ _
  have ta : T ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have ra : R+1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have ha : (diagonal B).eval A ≠ 0 := by
    intro hz
    have e : A ≤ R := hR (show A ∈ {z | IsRoot (diagonal B) z} from hz)
    omega
  let p := ((diagonal B).eval A).natAbs + 1
  have hp : 0 < p := Nat.succ_pos _
  have hpi : 0 < (p : ℤ) := by exact_mod_cast hp
  have hn : ¬ (p : ℤ) ∣ (diagonal B).eval A := by
    intro dv
    have d := Int.natAbs_dvd_natAbs.mpr dv
    rw [Int.natAbs_natCast] at d
    exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) d)
  let F := (sextic a b c).comp (C A + C (p : ℤ) * X)
  have ev (i : ℕ) : F.eval (i : ℤ) = (sextic a b c).eval (A + (p : ℤ) * i) := by
    simp [F,eval_comp]
  refine ⟨F,?_,?_,?_⟩
  · unfold F
    rw [natDegree_comp, sextic_degree, natDegree_C_add, natDegree_C_mul_X _ hpi.ne', mul_one]
  · intro i j hij
    simp only [ev]
    apply hT
    · exact ta.trans (le_add_of_nonneg_right (by positivity))
    exact add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hpi) _
  · rw [show (fun i : ℕ => F.eval (i : ℤ)) = _ from funext ev]
    exact one_class h na hp hn

end SidonSextics
