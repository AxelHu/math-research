import PrimeObstruction.IntegralTests
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Total degree of the alternating coefficients -/

noncomputable section
namespace PrimeObstruction.Integral

open MvPolynomial
variable {R σ ι : Type*} [CommRing R]
variable (Z Y V : ι → MvPolynomial σ R)
variable (hz : ∀ i, (Z i).totalDegree ≤ 1)
variable (hy : ∀ i, (Y i).totalDegree = 0)
variable (hv : ∀ i, (V i).totalDegree = 0)

include hz in
lemma scalar_degree (l : Signed ι) (n : ℕ) : (scalar Z l n).totalDegree ≤ n := by
  induction l generalizing n with
  | nil =>
    cases n <;> simp [scalar, unitSeries]
  | cons i l ih =>
    rcases i with ⟨i,b⟩
    induction n with
    | zero => simp [scalar_zero]
    | succ n hn =>
      cases b
      · rw [scalar, backward]
        refine (totalDegree_sub _ _).trans (max_le (ih _) ((totalDegree_mul _ _).trans ?_))
        have hi := hz i
        rw [scalar] at hn
        omega
      · rw [scalar, forward]
        refine (totalDegree_add _ _).trans (max_le (ih _) ((totalDegree_mul _ _).trans ?_))
        have hi := hz i
        have hh := ih n
        omega

lemma score_degree {W : ι → MvPolynomial σ R} {n : ℕ}
    (hw : ∀ i, (W i).totalDegree ≤ n) (l : Signed ι) :
    (score l W).totalDegree ≤ n := by
  induction l with
  | nil => simp [score]
  | cons i l ih =>
    simp only [score, List.map_cons, List.sum_cons] at ih ⊢
    refine (totalDegree_add _ _).trans (max_le ?_ ih)
    cases i.2 <;> simpa using hw i.1

include hz hv in
lemma grad_degree (l : Signed ι) (n : ℕ) : (grad Z l V (n+1)).totalDegree ≤ n := by
  rw [grad]
  apply score_degree
  intro i
  refine (totalDegree_mul _ _).trans ?_
  rw [hv, zero_add]
  exact scalar_degree Z hz ((i,false)::l) n

include hz hy hv in
lemma polar_degree (l : Signed ι) (n : ℕ) :
    (polar (n+1) Z Y V l).totalDegree ≤ n := by
  induction l with
  | nil => simp [polar]
  | cons i l ih =>
    rcases i with ⟨i,b⟩
    cases b
    · rw [polar]
      refine (totalDegree_sub _ _).trans (max_le ih ((totalDegree_mul _ _).trans ?_))
      rw [hy, zero_add]
      exact grad_degree Z V hz hv _ n
    · rw [polar]
      refine (totalDegree_add _ _).trans (max_le ih ((totalDegree_mul _ _).trans ?_))
      rw [hy, zero_add]
      exact grad_degree Z V hz hv _ n

lemma polar_zero {K : Type*} [CommRing K] (X U W : ι → K) (l : Signed ι) :
    polar 0 X U W l = 0 := by
  rw [← polar_varied]
  rfl

include hz hy hv in
lemma area_degree (l : Signed ι) (n : ℕ) (hne : area n Z Y V l ≠ 0) :
    (area n Z Y V l).totalDegree < n := by
  cases n with
  | zero => simp [area, polar_zero] at hne
  | succ n =>
    apply Nat.lt_succ_of_le
    exact (totalDegree_sub _ _).trans
      (max_le (polar_degree Z Y V hz hy hv l n) (polar_degree Z V Y hz hv hy l n))

end PrimeObstruction.Integral
