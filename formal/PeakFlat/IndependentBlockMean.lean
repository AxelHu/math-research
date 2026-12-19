import PeakFlat.LocalClockTailError

/-! The real conditional block mean of the product phase is close to
the mth power of the common height if the single-copy row sums are
uniformly close. The bound uses m times the single-copy error. -/
noncomputable section
namespace PeakFlat.IndependentBlockMean
open Finset
open PeakFlat.FiniteClockPaths PeakFlat.SynchronousClockPaths PeakFlat.ClockPathClipping
  PeakFlat.LocalClockTailError
variable {S E : Type*} [Fintype E]

def singleComplexMean (p : S→E→ℝ) (next : S→E→S) (L : ℕ→S→E→ℂ)
    (t N : ℕ) (s : S) :=
  ∑ w : Fin N→E,(weight p next N s w:ℂ)*pathProduct next L t N s w

theorem joint_phase_mean_exact (p : S→E→ℝ) (next : S→E→S) (L : ℕ→S→E→ℂ)
    (t N m : ℕ) (s : Fin m→S) :
    (∑ w : Fin N→Fin m→E,(weight (jointP p) (jointNext next) N s w:ℂ)*
      pathProduct (jointNext next) (jointL L) t N s w)=∏ a,singleComplexMean p next L t N (s a) := by
  classical
  let f (a : Fin m) (w : Fin N→E) :=
    (weight p next N (s a) w:ℂ)*pathProduct next L t N (s a) w
  let F (W : Fin m→Fin N→E) := ∏ a,f a (W a)
  have H := (Equiv.piComm (fun (_ : Fin N) (_ : Fin m)=>E)).sum_comp F
  change (∑ w : Fin N→Fin m→E,F (fun a j=>w j a))=∑ W,F W at H
  conv_rhs => unfold singleComplexMean
  change _=∏ a,∑ w,f a w
  rw [Fintype.prod_sum,←H]
  refine sum_congr rfl (fun w _=>?_ )
  simp only [F,f,joint_weight_product,joint_phase_product,Complex.ofReal_prod,Finset.prod_mul_distrib]

theorem singleComplexMean_norm (p : S→E→ℝ) (next : S→E→S) (L : ℕ→S→E→ℂ)
    (hP : ∀ s e,0≤p s e) (hMass : ∀ s,∑ e,p s e=1)
    (hL : ∀ t s e,‖L t s e‖=1) (t N : ℕ) (s : S) :
    ‖singleComplexMean p next L t N s‖≤1 := by
  have H := norm_sum_le (Finset.univ : Finset (Fin N→E))
    (fun w=>(weight p next N s w:ℂ)*pathProduct next L t N s w)
  have h (w : Fin N→E) : ‖(weight p next N s w:ℂ)*pathProduct next L t N s w‖=weight p next N s w := by
    rw [norm_mul,pathProduct_norm_one next L hL,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg p next hP _ _ _),mul_one]
  simp only [h,weight_sum_one p next hMass N s] at H
  exact H

theorem joint_block_conditional_mean (p : S→E→ℝ) (next : S→E→S) (L : ℕ→S→E→ℂ)
    (hP : ∀ s e,0≤p s e) (hMass : ∀ s,∑ e,p s e=1)
    (hL : ∀ t s e,‖L t s e‖=1) (t N m : ℕ) (s : Fin m→S)
    {θ ε : ℝ} (hθ : 0≤θ) (hθ₁ : θ≤1)
    (hRow : ∀ u,‖singleComplexMean p next L t N u-(θ:ℂ)‖≤ε)
    (hE : (m:ℝ)*ε≤θ^m/4) :
    3*θ^m/4≤∑ w : Fin N→Fin m→E,weight (jointP p) (jointNext next) N s w*
      (pathProduct (jointNext next) (jointL L) t N s w).re := by
  let c (a : Fin m) := singleComplexMean p next L t N (s a)
  let M := ∑ w : Fin N→Fin m→E,weight (jointP p) (jointNext next) N s w*
      (pathProduct (jointNext next) (jointL L) t N s w).re
  have hM : M=(∏ a,c a).re := by
    have H := congrArg Complex.re (joint_phase_mean_exact p next L t N m s)
    simpa only [M,c,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H
  have H := norm_finset_prod_sub_prod_le (Finset.univ : Finset (Fin m)) c (fun _=>(θ:ℂ))
    (fun a _=>singleComplexMean_norm p next L hP hMass hL t N (s a)) (fun _ _=>by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hθ]
      exact hθ₁)
  have hD : ‖(∏ a,c a)-(θ:ℂ)^m‖≤(m:ℝ)*ε := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
    refine H.trans ?_
    have H' := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin m))) (fun a _=>hRow (s a))
    simpa only [c,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using H'
  have R := (Complex.abs_re_le_norm ((∏ a,c a)-(θ:ℂ)^m)).trans (hD.trans hE)
  rw [Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re,←hM] at R
  change _≤M
  linarith only [(abs_le.mp R).1]

omit [Fintype E] in
theorem pathProduct_add_clock {M : Type*} [Monoid M] (next : S→E→S) (L : ℕ→S→E→M)
    (t u n : ℕ) (s : S) (w : Fin n→E) :
    pathProduct next L (t+u) n s w=pathProduct next (fun j=>L (t+j)) u n s w := by
  induction n generalizing u s with
  | zero => rfl
  | succ n ih =>
    simp only [pathProduct]
    rw [Nat.add_assoc,ih]

theorem central_row_translation (p : S→E→ℝ) (next : S→E→S) (a : ℤ→S→E→ℂ)
    (r j : ℕ) (s : S) :
    singleComplexMean p next (fun t=>a ((center r j:ℤ)-t)) (j*stride r) (stride r) s =
      singleComplexMean p next (fun t=>a ((2*r+1:ℕ)-(t:ℤ))) 0 (stride r) s := by
  unfold singleComplexMean
  refine sum_congr rfl (fun w _=>?_ )
  congr 1
  rw [show j*stride r=j*stride r+0 by simp,pathProduct_add_clock]
  congr 1
  funext t
  have h : ((center r j:ℤ)-((j*stride r+t:ℕ):ℤ))=((2*r+1:ℕ):ℤ)-(t:ℤ) := by
    simp only [center,Nat.cast_add,Nat.cast_one]
    ring
  exact congrArg a h

#print axioms joint_phase_mean_exact
#print axioms joint_block_conditional_mean
#print axioms central_row_translation
end PeakFlat.IndependentBlockMean
