import PeakFlat.MixedMarkovConvergence
import Mathlib.Data.Finset.Max

/-! From positivity of a finite-step Markov kernel to exponential
mixing of a recursion with a geometrically decaying forcing term. -/
noncomputable section
namespace PeakFlat.PrimitiveMarkovBlocks
open Finset Filter Topology PeakFlat.MarkovMinorization PeakFlat.MixedMarkovConvergence
variable {S : Type*} [Fintype S]

theorem positive_kernel_minorization [Nonempty S] (P : S→S→ℝ) (π : S→ℝ)
    (hP : ∀ i j,0<P i j) (hπ : ∀ j,π j≤1) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀ i j,δ*π j≤P i j := by
  classical
  obtain ⟨x,_,hx⟩ := exists_min_image (univ : Finset (S×S)) (fun x=>P x.1 x.2)
    (univ_nonempty_iff.mpr inferInstance)
  refine ⟨min 1 (P x.1 x.2),lt_min zero_lt_one (hP _ _),min_le_left _ _,?_⟩
  intro i j
  have hp : 0≤min 1 (P x.1 x.2) := le_min zero_le_one (hP _ _).le
  exact (mul_le_of_le_one_right hp (hπ j)).trans
    ((min_le_right _ _).trans (hx (i,j) (mem_univ _)))

private theorem step_add (P : S→S→ℝ) (v e : S→ℂ) :
    step P (v+e)=step P v+step P e := by
  ext i
  simp only [step, weighted, Pi.add_apply, mul_add, sum_add_distrib]

private theorem step_const (P : S→S→ℝ) (hRows : ∀ i,∑ j,P i j=1) (c : ℂ) :
    step P (fun _=> c)=fun _=> c := by
  ext i
  simp only [step,weighted,←sum_mul]
  have H : (∑ j,(P i j:ℂ))=1 := by exact_mod_cast hRows i
  rw [H,one_mul]

private theorem step_sub (P : S→S→ℝ) (v e : S→ℂ) :
    step P (v-e)=step P v-step P e := by
  ext i
  simp only [step, weighted, Pi.sub_apply, mul_sub, sum_sub_distrib]

def iterate (P : S→S→ℝ) : ℕ → (S→ℂ) → (S→ℂ)
  | 0 => id
  | n+1 => step P ∘ iterate P n

theorem block_error_estimate (P : S→S→ℝ)
    (hP : ∀ i j,0≤P i j) (hRows : ∀ i,∑ j,P i j=1)
    {E q : ℝ} (hE : 0≤E) (hq : 0≤q) (hq₁ : q≤1)
    (u e : ℕ → S→ℂ) (hRec : ∀ n,u (n+1)=step P (u n)+e n)
    (hError : ∀ n,‖e n‖≤E*q^n) (t k : ℕ) :
    ‖u (t+k)-iterate P k (u t)‖≤(k:ℝ)*E*q^t := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
      rw [iterate, Function.comp_apply, ←Nat.add_assoc, hRec]
      have heq : step P (u (t+k))+e (t+k)-step P (iterate P k (u t))
          =step P (u (t+k)-iterate P k (u t))+e (t+k) := by rw [step_sub]; abel
      rw [heq]
      have hErr := (hError (t+k)).trans (show E*q^(t+k)≤E*q^t by
        rw [pow_add,←mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hE (pow_nonneg hq _)) (pow_le_one₀ hq hq₁))
      exact (norm_add_le _ _).trans ((add_le_add
        ((row_norm _ _ hP hRows).trans ih) hErr).trans (by push_cast; ring_nf; exact le_rfl))

theorem iterate_constant (P : S→S→ℝ) (hRows : ∀ i,∑ j,P i j=1) (c : ℂ) (k : ℕ) :
    iterate P k (fun _=> c)=fun _=> c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate, Function.comp_apply, ih, step_const _ hRows]

theorem iterate_nonexpansive (P : S→S→ℝ) (hP : ∀ i j,0≤P i j)
    (hRows : ∀ i,∑ j,P i j=1) (v w : S→ℂ) (k : ℕ) :
    ‖iterate P k v-iterate P k w‖≤‖v-w‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      simp only [iterate,Function.comp_apply]
      rw [←step_sub]
      exact (row_norm _ _ hP hRows).trans ih

theorem forced_primitive_convergence [Nonempty S] (P Q : S→S→ℝ) (π : S→ℝ)
    (hπ : ∀ i,0≤π i) (hSum : ∑ i,π i=1)
    (hP : ∀ i j,0≤P i j) (hRows : ∀ i,∑ j,P i j=1)
    (hQ : ∀ i j,0<Q i j) (hQR : ∀ i,∑ j,Q i j=1)
    (hQStat : ∀ j,∑ i,π i*Q i j=π j)
    (k : ℕ) (hk : 0<k) (hQIter : ∀ v, step Q v=iterate P k v)
    {E q : ℝ} (hE : 0≤E) (hq : 0≤q) (hq₁ : q<1) (u e : ℕ → S→ℂ)
    (hRec : ∀ n,u (n+1)=step P (u n)+e n) (hError : ∀ n,‖e n‖≤E*q^n) :
    ∃ (z : ℂ) (B σ : ℝ), 0≤B ∧ 0<σ ∧ σ<1 ∧
      ∀ n i, ‖u n i-z‖≤ B*σ^(n/k) := by
  have hπ₁ (i:S) : π i≤1 := by
    rw [←hSum]; exact single_le_sum (fun j _=>hπ j) (mem_univ i)
  obtain ⟨δ,hδ,hδ₁,hM⟩ := positive_kernel_minorization Q π hQ hπ₁
  let v n := u (n*k)
  let err n := v (n+1)-step Q (v n)
  have hB (n : ℕ) : ‖err n‖≤((k:ℝ)*E)*(q^k)^n := by
    have H := block_error_estimate P hP hRows hE hq hq₁.le u e hRec hError (n*k) k
    simpa only [err,v,hQIter,Nat.add_mul,one_mul,pow_mul'] using H
  have hv (n : ℕ) : v (n+1)=step Q (v n)+err n := by dsimp [err]; abel
  obtain ⟨z,B,σ,hB₀,hσ₀,hσ₁,h⟩ := forced_markov_exponential_convergence Q π hπ hSum
    hQR hQStat hδ hδ₁ hM (mul_nonneg (Nat.cast_nonneg _) hE) (pow_nonneg hq _)
    (pow_lt_one₀ hq hq₁ hk.ne') v err hv hB
  let τ := max σ (q^k)
  have hτ₀ : 0<τ := hσ₀.trans_le (le_max_left _ _)
  have hτ₁ : τ<1 := max_lt hσ₁ (pow_lt_one₀ hq hq₁ hk.ne')
  refine ⟨z,B+(k:ℝ)*E,τ,add_nonneg hB₀ (by positivity),hτ₀,hτ₁,?_⟩
  intro n i
  let j := n/k
  let r := n%k
  have hn : j*k+r=n := by
    dsimp [j,r]; rw [Nat.mul_comm, Nat.add_comm]; exact Nat.mod_add_div _ _
  have hr : r≤k := (Nat.mod_lt _ hk).le
  have hb := block_error_estimate P hP hRows hE hq hq₁.le u e hRec hError (j*k) r
  have hu : ‖u (j*k)-(fun _=> z)‖≤B*σ^j := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB₀ (pow_nonneg hσ₀.le _))).mpr
    exact h j
  have hi : ‖iterate P r (u (j*k))-(fun _=> z)‖≤B*σ^j := by
    nth_rw 1 [←iterate_constant P hRows z r]
    exact (iterate_nonexpansive _ hP hRows _ _ _).trans hu
  have hbp : (r:ℝ)*E*q^(j*k)≤((k:ℝ)*E)*τ^j := by
    have hr' : (r:ℝ)≤(k:ℝ) := by exact_mod_cast hr
    rw [pow_mul']
    exact mul_le_mul (mul_le_mul_of_nonneg_right hr' hE)
      (pow_le_pow_left₀ (pow_nonneg hq _) (le_max_right _ _) _)
      (pow_nonneg (pow_nonneg hq _) _) (by positivity)
  have hip : B*σ^j≤B*τ^j := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hσ₀.le (le_max_left _ _) _) hB₀
  have H := (norm_le_pi_norm (u n-(fun _=>z)) i).trans (show ‖u n-(fun _=>z)‖
      ≤ (B+(k:ℝ)*E)*τ^j by
    nth_rw 1 [←hn]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (iterate P r (u (j*k))) _).trans ?_
    exact (add_le_add (hb.trans hbp) (hi.trans hip)).trans (le_of_eq (by ring)))
  exact H

#print axioms forced_primitive_convergence
end PeakFlat.PrimitiveMarkovBlocks
