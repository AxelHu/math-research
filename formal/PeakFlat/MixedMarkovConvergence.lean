import PeakFlat.MarkovMinorization
import Mathlib.Analysis.SpecificLimits.Normed

/-! A forced, minorized Markov recursion converges exponentially to a
constant vector. The stationary mean converges by summing errors and
the zero-mean component by a strictly contracting recurrence. -/
noncomputable section
namespace PeakFlat.MixedMarkovConvergence
open PeakFlat.MarkovMinorization Finset Filter Topology
variable {S : Type*} [Fintype S]

def center (π : S→ℝ) (v : S→ℂ) (i : S) := v i-weighted π v

private theorem weighted_add (π : S→ℝ) (v w : S→ℂ) :
    weighted π (v+w)=weighted π v+weighted π w := by
  simp only [weighted,Pi.add_apply,mul_add,sum_add_distrib]

private theorem weighted_eq_const (π : S→ℝ) (hSum : ∑ i,π i=1)
    (z : ℂ) : weighted π (fun _ => z)=z := by
  unfold weighted
  rw [←sum_mul]
  have he : (∑ i,(π i:ℂ))=1 := by exact_mod_cast hSum
  rw [he,one_mul]

theorem weighted_center_zero (π : S→ℝ) (hSum : ∑ i,π i=1)
    (v : S→ℂ) : weighted π (center π v)=0 := by
  have he : center π v = v-(fun _ => weighted π v) := rfl
  rw [he]
  have J : weighted π (v-(fun _ => weighted π v)) =
      weighted π v-weighted π (fun _=> weighted π v) := by
    simp only [weighted,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [J,weighted_eq_const π hSum,sub_self]

theorem weighted_stationary_step (P : S→S→ℝ) (π : S→ℝ)
    (hInv : ∀ j,∑ i,π i*P i j=π j) (v : S→ℂ) :
    weighted π (step P v)=weighted π v := by
  simp only [weighted,step,mul_sum,←mul_assoc _ _ (v _)]
  rw [sum_comm]
  congr 1
  funext j
  rw [←sum_mul]
  have H : (∑ i,(π i:ℂ)*(P i j:ℂ))=(π j:ℂ) := by exact_mod_cast hInv j
  rw [H]

theorem center_norm_le (π : S→ℝ) (hπ : ∀ i,0≤π i) (hSum : ∑ i,π i=1)
    (v : S→ℂ) : ‖center π v‖≤2*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤2*‖v‖)).mpr
  intro i
  have hm : ‖weighted π v‖≤‖v‖ := by simpa only [hSum,one_mul] using weighted_norm π v hπ
  exact (norm_sub_le _ _).trans (by linarith only [norm_le_pi_norm v i,hm])

theorem center_step_add (P : S→S→ℝ) (π : S→ℝ)
    (hInv : ∀ j,∑ i,π i*P i j=π j) (hRows : ∀ i,∑ j,P i j=1)
    (v e : S→ℂ) :
    center π (step P v+e)=step P (center π v)+center π e := by
  ext i
  have hx : step P (center π v) i=step P v i-weighted π v := by
    unfold step
    suffices H : weighted (P i) (center π v) =
        weighted (P i) v-weighted (P i) (fun _=> weighted π v) by
      rw [H,weighted_eq_const _ (hRows i)]
    simp only [center,weighted,mul_sub,sum_sub_distrib]
  simp only [Pi.add_apply]
  rw [hx,center,weighted_add,weighted_stationary_step P π hInv,center]
  simp only [Pi.add_apply]
  ring

theorem forced_markov_exponential_convergence (P : S→S→ℝ) (π : S→ℝ)
    (hπ : ∀ i,0≤π i) (hSum : ∑ i,π i=1) (hRows : ∀ i,∑ j,P i j=1)
    (hInv : ∀ j,∑ i,π i*P i j=π j)
    {δ E q : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hMinor : ∀ i j,δ*π j≤P i j)
    (hE : 0≤E) (hq : 0≤q) (hq₁ : q<1) (u e : ℕ → S→ℂ)
    (hStep : ∀ n,u (n+1)=step P (u n)+e n) (hError : ∀ n,‖e n‖≤E*q^n) :
    ∃ (z : ℂ) (B σ : ℝ), 0≤B ∧ 0<σ ∧ σ<1 ∧
       ∀ n i,‖u n i-z‖≤B*σ^n := by
  let a := 1-δ
  have ha : 0≤a := sub_nonneg.mpr hδ₁
  have ha₁ : a<1 := by dsimp [a]; linarith
  let σ := (max a q+1)/2
  have hmax₁ : max a q<1 := max_lt ha₁ hq₁
  have has : a<σ := by
    have H := le_max_left a q
    dsimp [σ]; linarith
  have hqs : q≤σ := by
    have H := le_max_right a q
    dsimp [σ]; linarith
  have hs : 0<σ := ha.trans_lt has
  have hs₁ : σ<1 := by dsimp [σ]; linarith
  let H := ‖center π (u 0)‖+2*E/(σ-a)
  have hH₀ : ‖center π (u 0)‖≤H :=
    le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr has.le))
  have hH : 0≤H := (norm_nonneg _).trans hH₀
  have hScale : a*H+2*E≤σ*H := by
    have J : 2*E/(σ-a)≤H := le_add_of_nonneg_left (norm_nonneg _)
    have K := (div_le_iff₀ (sub_pos.mpr has)).mp J
    nlinarith only [K]
  have hCenterStep (n : ℕ) : ‖center π (u (n+1))‖≤a*‖center π (u n)‖+(2*E)*q^n := by
    rw [hStep,center_step_add P π hInv hRows]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact minorized_center_contract _ _ _ hδ₁ hMinor hSum (hCenter:=weighted_center_zero π hSum _)
        hRows
    · exact (center_norm_le π hπ hSum _).trans <| by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hError n) (by norm_num : (0:ℝ)≤2)
  have hc n := forced_geometric_induction (fun n=>‖center π (u n)‖)
    ha hq hqs (by positivity : 0≤2*E) hH₀ hScale hCenterStep n
  let m n := weighted π (u n)
  have hmean (n : ℕ) : dist (m n) (m (n+1))≤E*q^n := by
    rw [dist_comm, dist_eq_norm,show m (n+1)=m n+weighted π (e n) by
      simp only [m,hStep,weighted_add,weighted_stationary_step P π hInv],add_sub_cancel_left]
    have hw : ‖weighted π (e n)‖ ≤ ‖e n‖ := by
      simpa only [hSum,one_mul] using weighted_norm π (e n) hπ
    exact hw.trans (hError n)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q E hq₁ hmean)
  let J := E/(1-q)
  have hJ : 0≤J := div_nonneg hE (sub_pos.mpr hq₁).le
  refine ⟨z,H+J,σ,add_nonneg hH hJ,hs,hs₁,?_⟩
  intro n i
  have hm := dist_le_of_le_geometric_of_tendsto q E hq₁ hmean hz n
  have hm' : ‖m n-z‖≤J*σ^n := by
    rw [dist_eq_norm] at hm
    exact hm.trans (by
      have H₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqs n) hJ
      simpa only [J, div_mul_eq_mul_div] using H₀)
  calc
    ‖u n i-z‖ = ‖center π (u n) i+(m n-z)‖ := by congr 1; dsimp [center,m]; ring
    _ ≤ ‖center π (u n) i‖+‖m n-z‖ := norm_add_le _ _
    _ ≤ H*σ^n+J*σ^n := add_le_add ((norm_le_pi_norm _ _).trans (hc n)) hm'
    _ = (H+J)*σ^n := (add_mul _ _ _).symm

#print axioms forced_markov_exponential_convergence
end PeakFlat.MixedMarkovConvergence
