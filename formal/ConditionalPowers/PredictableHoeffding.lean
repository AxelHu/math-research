import ConditionalPowers.CopyHoeffding
import ConditionalPowers.Histories

/-! Finite conditional Hoeffding on the true past. The next transition
may be a different law at every node; no independence between
successive transitions is assumed. -/
noncomputable section
namespace ConditionalPowers.PredictableHoeffding
open Real Set Finset CopyHoeffding
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem predictable_centered_tail (p z : ℕ→I→ℝ) (K x : ℕ→I→I→ℝ)
    (hp : ∀ n i,0≤p n i) (hK : ∀ n i j,0≤K n i j)
    (hK1 : ∀ n i,∑ j,K n i j=1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hinit : ∑ i,p 0 i≤1) (hz0 : ∀ i,z 0 i=0)
    (hinc : ∀ n i j,K n i j≠0 → z (n+1) j-z n i=x n i j)
    (hm : ∀ n i,∑ j,K n i j*x n i j=0)
    {D δ : ℝ} (hD : 0<D) (hδ : 0≤δ) (hData : ∀ n i j,|x n i j|≤D) (n : ℕ) :
    (∑ i with δ*n≤z n i,p n i)≤exp (-(δ^2/(2*D^2))*n) := by
  let t := δ/D^2
  have ht : 0≤t := by dsimp only [t]; positivity
  let ε := D^2*t^2/2
  have hStep (k : ℕ) (i : I) :
      ∑ j,K k i j*exp (t*z (k+1) j-t*z k i)≤exp ε := by
    have H := one_copy_mgf (K k i) (x k i) (hK k i) (hK1 k i) (hm k i) hD.le (hData k i) (t:=t)
    refine le_trans ?_ H
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : K k i j=0
    · simp [hj]
    · rw [← mul_sub,hinc k i j hj]
  have H := ConditionalPowers.path_information p (fun k i=>t*z k i) K
    (exp_nonneg ε) hp (by simpa only [hz0,mul_zero,exp_zero,mul_one] using hinit) hrec hStep n
  have HH := ConditionalPowers.filtered_paths (p n) (fun i=>t*z n i) (hp n)
    (univ.filter (fun i=>δ*n≤z n i)) (a:=t*(δ*n))
    (fun i hi=>mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 ht) H
  refine HH.trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  dsimp only [ε,t]
  field_simp
  ring

/-- A lower bound on each node's expected label information yields
an exponentially small exceptional part with too little realized
information. The expectation may depend on the complete history. -/
theorem low_surprise_exception (p info mean : ℕ→I→ℝ)
    (K L : ℕ→I→I→ℝ) (locMean : ℕ→I→ℝ)
    (hp : ∀ n i,0≤p n i) (hK : ∀ n i j,0≤K n i j)
    (hK1 : ∀ n i,∑ j,K n i j=1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hinit : ∑ i,p 0 i≤1) (hz0 : ∀ i,info 0 i=0 ∧ mean 0 i=0)
    (hinc : ∀ n i j,K n i j≠0 →
        info (n+1) j-info n i=L n i j ∧ mean (n+1) j-mean n i=locMean n i)
    (hMean : ∀ n i,∑ j,K n i j*L n i j=locMean n i)
    {D u δ : ℝ} (hD : 0<D) (hδ : 0≤δ)
    (hU : ∀ n i,(u+δ)*n≤mean n i)
    (hData : ∀ n i j,|locMean n i-L n i j|≤D) (n : ℕ) :
    (∑ i with info n i≤u*n,p n i)≤exp (-(δ^2/(2*D^2))*n) := by
  have h := predictable_centered_tail p (fun n i=>mean n i-info n i) K
    (fun n i j=>locMean n i-L n i j) hp hK hK1 hrec hinit
    (fun i=>by dsimp only; rw [(hz0 i).1,(hz0 i).2,sub_zero])
    (fun n i j h=>by have e := hinc n i j h; linarith only [e.1,e.2])
    (fun n i=>by simp only [mul_sub,sum_sub_distrib,← sum_mul,hK1,one_mul,hMean,sub_self])
    hD hδ hData n
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>hp n i)) h
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  nlinarith only [hU n i,(Finset.mem_filter.mp hi).2]

end ConditionalPowers.PredictableHoeffding
