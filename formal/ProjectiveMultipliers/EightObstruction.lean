import ProjectiveMultipliers.SixTraces

/-! The eight-entry obstruction under the singular-incidence exclusion.
The last two matrices are arbitrary, including double eigenlines. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

private theorem fixed_line (X : Lift) : ∃ v : Vec, v ≠ 0 ∧ moves X v = 0 := by
  let t := (mat X).trace
  let d := (t^2-4)^((2:ℂ)⁻¹)
  have hd : d^2 = t^2-4 := Complex.cpow_ofNat_inv_pow _ 2
  let z := (t+d)/2
  have hz : z^2 - t*z + 1 = 0 := by
    unfold z
    linear_combination hd/4
  have hdet : (mat X).det = 1 := SpecialLinearGroup.det_coe X
  rw [Matrix.det_fin_two] at hdet
  have he : (mat X - z • (1 : Mat)).det = 0 := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      if_false, if_true, mul_one, mul_zero, sub_zero]
    have ht : t = mat X 0 0 + mat X 1 1 := Matrix.trace_fin_two _
    linear_combination hdet + hz + z*ht
  obtain ⟨v,hv,hg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hg
  refine ⟨v,hv,?_⟩
  simp only [moves,hg,wedge,Pi.smul_apply,smul_eq_mul]
  ring

private def reflection (v w : Vec) : Mat :=
  !![v 0*w 1 + v 1*w 0, -2*v 0*w 0; 2*v 1*w 1, -(v 1*w 0 + v 0*w 1)]

private theorem two_axes (v w : Vec) (h : wedge v w ≠ 0) :
    ∃ R : Lift, (∃ p, moves R p ≠ 0) ∧ moves R v = 0 ∧ moves R w = 0 := by
  have hd : (reflection v w).det = -(wedge v w)^2 := by
    simp only [reflection,wedge,Matrix.det_fin_two,of_apply,cons_val_zero,cons_val_one]
    ring
  have hne : (reflection v w).det ≠ 0 := by
    rw [hd]
    exact neg_ne_zero.mpr (pow_ne_zero 2 h)
  let c := (reflection v w).det⁻¹ ^ ((2:ℂ)⁻¹)
  have hc : c^2 = (reflection v w).det⁻¹ := Complex.cpow_ofNat_inv_pow _ 2
  have hc' : c ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hc
    exact inv_ne_zero hne hc.symm
  have hdet : (c • reflection v w).det = 1 := by
    rw [Matrix.det_smul,Fintype.card_fin,hc,inv_mul_cancel₀ hne]
  let R : Lift := ⟨c • reflection v w,hdet⟩
  have hr : mat R = c • reflection v w := rfl
  have hsum : moves R (v+w) = 2*c*(wedge v w)^2 := by
    simp only [moves,hr,wedge,Matrix.smul_apply,smul_eq_mul,mulVec,
      dotProduct,Fin.sum_univ_two,Pi.add_apply,reflection,of_apply,cons_val_zero,cons_val_one]
    ring
  refine ⟨R,⟨v+w,hsum ▸ ?_⟩,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero two_ne_zero hc') (pow_ne_zero 2 h)
  · simp only [moves,hr,wedge,Matrix.smul_apply,smul_eq_mul,mulVec,
      dotProduct,Fin.sum_univ_two,reflection,of_apply,cons_val_zero,cons_val_one]
    ring
  · simp only [moves,hr,wedge,Matrix.smul_apply,smul_eq_mul,mulVec,
      dotProduct,Fin.sum_univ_two,reflection,of_apply,cons_val_zero,cons_val_one]
    ring

private theorem two_fixed {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ R : Lift, (∃ p, moves R p ≠ 0) ∧ moves R v = 0 ∧ moves R w = 0 := by
  by_cases he : wedge v w = 0
  · have ht : ∃ u : Vec, wedge v u ≠ 0 := by
      rcases vec_ne hv with h₀ | h₁
      · exact ⟨![0,1],by simpa [wedge] using h₀⟩
      · exact ⟨![1,0],by simpa [wedge] using h₁⟩
    obtain ⟨u,hu⟩ := ht
    obtain ⟨R,hp,hr,_⟩ := two_axes v u hu
    exact ⟨R,hp,hr,parallel_moves R hv hw he hr⟩
  · exact two_axes v w he

private theorem fixed_inv {v : Vec} {X : Lift} (h : moves X v = 0) :
    moves X⁻¹ v = 0 := by
  have he : moves X⁻¹ v = -moves X v := by
    simp only [moves,wedge,mat,SpecialLinearGroup.coe_inv,adjugate_fin_two,
      of_apply,cons_val_zero,cons_val_one,mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [he,h,neg_zero]

private theorem shares {X A R : Lift} {v : Vec} (hv : v ≠ 0)
    (hx : moves (X*A) v = 0) (hr : moves R v = 0) :
    ¬ noCommonLine (X*A) (R⁻¹*X*A) := by
  intro hn
  have hy := common_ratio hv (fixed_inv hr) (fixed_inv hx)
  rw [inv_inv, ← mul_assoc] at hy
  exact (hn v hv).elim (fun h => h hx) (fun h => h hy)

/-- Six trace obstructions and two arbitrary further entries can all
be blocked by a single pair X,Y of projectively distinct matrices. -/
theorem eight_fail {H : Fin 6 → Lift} (h : excludesSingular H) (A B : Lift) :
    ∃ X Y : Lift, distinct X Y ∧
      (∀ i, traceSq (X * H i) = conj (traceSq (X * H i))) ∧
      ¬ noCommonLine (X*A) (Y*A) ∧ ¬ noCommonLine (X*B) (Y*B) := by
  obtain ⟨X,hx⟩ := six_normalized h
  obtain ⟨v,hv,hv'⟩ := fixed_line (X*A)
  obtain ⟨w,hw,hw'⟩ := fixed_line (X*B)
  obtain ⟨R,hp,hr,hr'⟩ := two_fixed hv hw
  refine ⟨X,R⁻¹*X,?_,hx,shares hv hv' hr,shares hw hw' hr'⟩
  unfold distinct
  rw [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
  exact hp

end ProjectiveMultipliers
