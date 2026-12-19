import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Pointwise strict loss on a countable alphabet gives exponential
loss on arbitrary families of words, provided the untwisted total over
the family is at least one. No uniform gap per symbol is assumed. -/

noncomputable section
namespace PeakCoeff
open Finset Topology Filter

variable {ι : Type*}

theorem word_total (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (n : ℕ) :
    HasSum (fun x : Fin n → ι => ∏ j, w (x j)) ((∑' i, w i)^n) := by
  induction n with
  | zero =>
    simpa only [pow_zero,Fin.prod_univ_zero] using
      (hasSum_unique (fun x : Fin 0 → ι => ∏ j, w (x j)))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ι)
    rw [← e.hasSum_iff,pow_succ']
    have hpos : 0 ≤ (fun x : Fin n → ι => ∏ j, w (x j)) := by
      intro x
      exact Finset.prod_nonneg (fun i _ => hw (x i))
    have hsum := hs.mul_of_nonneg ih.summable (fun i => hw i) hpos
    have ht := hs.hasSum.mul ih hsum
    simpa only [Function.comp_def,Fin.prod_univ_succ,e,
      Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ] using ht

/-- A high power of the one-letter loss makes the total weighted mass
small even if the ratios approach one along the tail. -/
theorem contraction_barrier (w r : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    ∃ (a : ℝ) (v : ι → ℝ), 0 < a ∧ a < 1 ∧ (∀ i, 0 ≤ v i) ∧
      Summable v ∧ (∑' i, v i) < 1 ∧
      ∀ (n : ℕ) (x : Fin n → ι),
       (∏ j, w (x j) * r (x j)) ≤ a^n * (∏ j, w (x j)) + ∏ j, v (x j) := by
  let u := fun (k : ℕ) i => w i * (r i)^k
  have hu (k : ℕ) (i : ι) : 0 ≤ u k i ∧ u k i ≤ w i :=
    ⟨mul_nonneg (hw i) (pow_nonneg (hr i).1 _),
      mul_le_of_le_one_right (hw i) (pow_le_one₀ (hr i).1 (hr i).2.le)⟩
  have hl : Tendsto (fun k => ∑' i, u k i) atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (f:=u) (g:=fun _=>0) hs
      (fun i => by
        simpa only [u,mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (hr i).1 (hr i).2).const_mul (w i))
      (Eventually.of_forall (fun k i => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hu k i).1]
        exact (hu k i).2))
    simpa only [tsum_zero] using ht
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one))).exists
  let T := ∑' i, u k i
  have ht : T < 1 := hk
  have hc : Tendsto (fun a : ℝ => a^k) (𝓝[<] 1) (𝓝 1) := by
    simpa only [one_pow,id_eq] using ((continuous_id.pow k).continuousWithinAt
      (s:=Set.Iio (1:ℝ)) (x:=(1:ℝ))).tendsto
  obtain ⟨a,hTa,ha,h1⟩ := ((hc.eventually (lt_mem_nhds ht)).and
    ((Ioo_mem_nhdsLT (show (0:ℝ)<1 from zero_lt_one)) :
      ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1)).exists
  let v := fun i => u k i / a^k
  have hs' : Summable (u k) := Summable.of_nonneg_of_le (fun i => (hu k i).1)
    (fun i => (hu k i).2) hs
  have hv (i : ι) : 0 ≤ v i := div_nonneg (hu k i).1 (pow_nonneg ha.le _)
  refine ⟨a,v,ha,h1,hv,hs'.div_const _,?_,?_⟩
  · unfold v
    rw [tsum_div_const,div_lt_one (by positivity)]
    exact hTa
  intro n x
  rw [Finset.prod_mul_distrib]
  have hp := Finset.prod_nonneg (s:=univ) (f:=fun j => w (x j)) (fun _ _ => hw _)
  by_cases h : (∏ j, r (x j)) ≤ a^n
  · exact le_add_of_le_of_nonneg
      ((mul_le_mul_of_nonneg_left h hp).trans_eq (mul_comm _ _))
      (Finset.prod_nonneg fun _ _ => hv _)
  · have H : (a^n)^k ≤ (∏ j, r (x j))^k := by
      exact pow_le_pow_left₀ (by positivity) (not_le.mp h).le _
    have H' : (∏ j, w (x j)) ≤ ∏ j, v (x j) := by
      simp only [v,u,Finset.prod_div_distrib,Finset.prod_mul_distrib,
        Finset.prod_pow,Finset.prod_const,card_univ,Fintype.card_fin]
      exact (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left H hp)
    have hr' : (∏ j, r (x j)) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => (hr _).1) (fun _ _ => (hr _).2.le)
    exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg ha.le _) hp)
      ((mul_le_of_le_one_right hp hr').trans H')

end PeakCoeff
