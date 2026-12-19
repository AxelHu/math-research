import PeakFlat.PositiveMarkovPowers
import PeakFlat.MixedMarkovConvergence

/-! A positive stochastic power gives a uniform geometric
operator-norm approach to the stationary rank-one projection. -/
noncomputable section
namespace PeakFlat.PrimitiveMixingOperator
open PeakFlat.MarkovMinorization PeakFlat.PrimitiveMarkovBlocks PeakFlat.MixedMarkovConvergence
  PeakFlat.PositiveMarkovPowers
open Finset
variable {S : Type*} [Fintype S]

private theorem step_sub_map (P : S→S→ℝ) (u v : S→ℂ) :
    step P (u-v)=step P u-step P v := by
  ext i
  simp only [step,weighted,Pi.sub_apply,mul_sub,sum_sub_distrib]

private theorem iterate_sub_map (P : S→S→ℝ) (u v : S→ℂ) (n : ℕ) :
    iterate P n (u-v)=iterate P n u-iterate P n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate,Function.comp_apply,ih,step_sub_map]

private theorem iterate_add_comp (P : S→S→ℝ) (m n : ℕ) (v : S→ℂ) :
    iterate P (m+n) v=iterate P m (iterate P n v) := by
  induction m with
  | zero => simp only [zero_add,iterate,id_eq]
  | succ m ih => simp only [Nat.succ_add,iterate,Function.comp_apply,ih]

private theorem iterate_zero (P : S→S→ℝ) (n : ℕ) : iterate P n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      ext i
      simp only [iterate,Function.comp_apply,ih,step,weighted,Pi.zero_apply,mul_zero,sum_const_zero]

theorem primitive_power_rank_one [Nonempty S] (P : S→S→ℝ) (π : S→ℝ)
    (hP : ∀ i j,0≤P i j) (hRows : ∀ i,∑ j,P i j=1)
    (hπ : ∀ i,0≤π i) (hπ₁ : ∑ j,π j=1)
    (hStat : ∀ j,∑ i,π i*P i j=π j) (D : ℕ)
    (hPos : ∀ i j,0<power P D i j) :
    ∃ δ : ℝ,0<δ ∧ δ≤1 ∧ ∀ (n : ℕ) (v : S→ℂ),
      ‖iterate P n v-(fun _=>weighted π v)‖ ≤ 2*(1-δ)^(n/D)*‖v‖ := by
  let Q := power P D
  have hπLe (i : S) : π i≤1 := by rw [←hπ₁]; exact single_le_sum (fun j _=>hπ j) (mem_univ i)
  obtain ⟨δ,hδ,hδ₁,hM⟩ := positive_kernel_minorization Q π hPos hπLe
  have hQ : ∀ i,∑ j,Q i j=1 := power_rows P hRows D
  have hQS : ∀ j,∑ i,π i*Q i j=π j := power_stationary P π hStat D
  have hEq (m : ℕ) (v : S→ℂ) : iterate Q m v=iterate P (m*D) v := by
    induction m with
    | zero => simp only [zero_mul,iterate,id_eq]
    | succ m ih =>
        simp only [iterate,Function.comp_apply,ih,Nat.succ_mul]
        rw [Nat.add_comm,iterate_add_comp]
        exact power_step_eq_iterate P D _
  have hCenterIter (z : S→ℂ) (hZero : weighted π z=0) :
      ∀ m,weighted π (iterate Q m z)=0 ∧ ‖iterate Q m z‖≤(1-δ)^m*‖z‖ := by
    intro m
    induction m with
    | zero => simp only [iterate,id_eq,pow_zero,one_mul,le_rfl,and_true,hZero]
    | succ m ih =>
        simp only [iterate,Function.comp_apply]
        refine ⟨(weighted_stationary_step _ _ hQS _).trans ih.1,?_⟩
        exact (minorized_center_contract Q π _ hδ₁ hM hπ₁ hQ ih.1).trans (by
          have H := mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hδ₁)
          simpa only [pow_succ',mul_assoc] using H)
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro n v
  let z := center π v
  have hZ : z=v-(fun _=>weighted π v) := rfl
  have hZ₀ : weighted π z=0 := weighted_center_zero π hπ₁ v
  have hZB : ‖z‖≤2*‖v‖ := center_norm_le π hπ hπ₁ v
  have hBlock := (hCenterIter z hZ₀ (n/D)).2
  rw [hEq] at hBlock
  have hTime : n%D+n/D*D=n := by rw [Nat.mul_comm,Nat.mod_add_div]
  have H : ‖iterate P n z‖≤(1-δ)^(n/D)*‖z‖ := by
    nth_rw 1 [←hTime]
    rw [iterate_add_comp]
    have H := iterate_nonexpansive P hP hRows (iterate P (n/D*D) z) 0 (n%D)
    rw [iterate_zero,sub_zero,sub_zero] at H
    exact H.trans hBlock
  have he : iterate P n z=iterate P n v-(fun _=>weighted π v) := by
    rw [hZ,iterate_sub_map,iterate_constant P hRows]
  rw [←he]
  refine H.trans ?_
  have J := mul_le_mul_of_nonneg_left hZB (pow_nonneg (sub_nonneg.mpr hδ₁) (n/D))
  calc
    _ ≤ (1-δ)^(n/D)*(2*‖v‖) := J
    _ = _ := by ring

#print axioms primitive_power_rank_one
end PeakFlat.PrimitiveMixingOperator
