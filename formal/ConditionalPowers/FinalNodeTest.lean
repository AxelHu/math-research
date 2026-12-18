import ConditionalPowers.VectorCopyTail
import Mathlib.Tactic

/-! At the last node only the remaining bounded, centered copy
residuals enter. The normalized terminal hit is dominated by the
same Gaussian potential, with uniform cost and no gain. -/
noncomputable section
namespace ConditionalPowers.FinalNodeTest
open Finset Real NormalizedCopies VectorCopyTail Metric
open scoped RealInnerProductSpace
variable {V I J K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [DecidableEq J] [Fintype K] [Nonempty K]

theorem terminal_hit_gaussian
    (p : J→I→ℝ) (Z : J→I→V) (hp : ∀ j i,0≤p j i) (hp1 : ∀ j,∑ i,p j i=1)
    (b : OrthonormalBasis K ℝ V) (hJ : 0<(Fintype.card J:ℝ))
    (hm : ∀ k j,∑ i,p j i*⟪b k,Z j i⟫=0) {D a r : ℝ}
    (hD : 0<D) (hZ : ∀ j i,‖Z j i‖≤D) (ha : 0≤a)
    (hSmall : a≤1/(8*D^2*(Fintype.card K:ℝ))) (hr : r≤1) (y : V) :
    (∑ w : J→I with dist (normalizedPosition Z w) y≤r, ∏ j,p j (w j)) ≤
      max (exp (4*a)) (2*(Fintype.card K:ℝ))*exp (-a*‖y‖^2) := by
  classical
  let d := (Fintype.card K:ℝ)
  let W (w : J→I) : ℝ := ∏ j,p j (w j)
  let Q := max (exp (4*a)) (2*d)
  have hW : ∀ w,0≤W w := fun w=>Finset.prod_nonneg (fun j _=>hp j (w j))
  have hTotal : ∑ w,W w=1 := by
    unfold W
    rw [← Fintype.prod_sum]
    simp only [hp1,Finset.prod_const_one]
  change (∑ w with dist (normalizedPosition Z w) y≤r,W w)≤Q*exp (-a*‖y‖^2)
  by_cases hy : ‖y‖≤2
  · have hQ : exp (4*a)≤Q := le_max_left _ _
    have hExp : 1≤exp (4*a)*exp (-a*‖y‖^2) := by
      rw [← exp_add,← exp_zero]
      apply exp_le_exp.mpr
      nlinarith only [mul_nonneg ha (show 0≤4-‖y‖^2 by nlinarith [norm_nonneg y])]
    calc
      _ ≤ ∑ w,W w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by aesop)
      _ = 1 := hTotal
      _ ≤ exp (4*a)*exp (-a*‖y‖^2) := hExp
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ (exp_nonneg _)
  · have hQ : 2*d≤Q := le_max_right _ _
    have hd : 0<d := by
      dsimp only [d]
      exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
    have ht : 0≤‖y‖/2 := by positivity
    have hSubset : (univ.filter (fun w : J→I=>dist (normalizedPosition Z w) y≤r)) ⊆
        univ.filter (fun w : J→I=>‖y‖/2≤‖normalizedPosition Z w‖) := by
      intro w hw
      have hh := (Finset.mem_filter.mp hw).2
      have hh' := dist_triangle y (normalizedPosition Z w) 0
      rw [dist_zero_right,dist_zero_right,dist_comm y] at hh'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith [lt_of_not_ge hy]⟩
    have htExp : -(‖y‖/2)^2/(2*D^2*d)≤ -a*‖y‖^2 := by
      have hH : 0<8*D^2*d := by positivity
      have hEq : -(‖y‖/2)^2/(2*D^2*d)=-(1/(8*D^2*d))*‖y‖^2 := by
        field_simp
        ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hSmall) (sq_nonneg _)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSubset (by aesop)).trans
      ((copy_euclidean_tail p Z hp hp1 b hJ hm hD hZ ht).trans
      (mul_le_mul hQ (exp_le_exp.mpr htExp) (exp_nonneg _)
        ((show 0≤2*d by positivity).trans hQ)))

#print axioms terminal_hit_gaussian
end ConditionalPowers.FinalNodeTest
