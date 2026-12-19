import PeakFlat.TimedUnweightedTransfer
import PeakFlat.MarkovUniformLanding
import PeakFlat.PeakComponentHeight

/-! A genuine positive-time stopped Fourier vector is dominated,
in absolute value, by its actual unweighted Markov landing law. -/
noncomputable section
namespace PeakFlat.StoppedFourierDomination
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.TimedUnweightedTransfer
  PeakFlat.MarkovMinorization PeakFlat.PositiveMarkovPowers PeakFlat.MarkovUniformLanding
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem stopped_norm_comparison (p : I→ℝ) (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (d : I→ℕ) (R : I→Equiv.Perm K)
    (α : ℕ→State K d→(I⊕Unit)→ℂ) (hα : ∀ n s e,‖α n s e‖≤1)
    (u : ℕ→State K d→ℂ)
    (hu : ∀ n s,u n s=∑ e,(prob d p s e:ℂ)*α n s e*u (n+1) (next d R s e))
    (n m : ℕ) (s : State K d) :
    ‖u n s‖≤∑ j,power (kernel d R p) m s j*‖u (n+m) j‖ := by
  have hstep (n : ℕ) (s : State K d) :
      ‖u n s‖≤∑ j,kernel d R p s j*‖u (n+1) j‖ := by
    have hU : (∑ e,prob d p s e*‖u (n+1) (next d R s e)‖) =
        ∑ j,kernel d R p s j*‖u (n+1) j‖ := by
      have he := congrFun (unweighted_eq_kernel p d R hp hm
        (fun j=>(‖u (n+1) j‖:ℂ))) s
      change (∑ e,(prob d p s e:ℂ)*1*(‖u (n+1) (next d R s e)‖:ℂ)) =
        ∑ j,(kernel d R p s j:ℂ)*(‖u (n+1) j‖:ℂ) at he
      simpa only [mul_one,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.ofReal_inj] using he
    rw [hu,hU.symm]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun e _=>?_))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (labeled_nonnegative d p hp s e)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (labeled_nonnegative d p hp s e) (hα n s e)) (norm_nonneg _)
  induction m generalizing n s with
  | zero =>
      classical
      simp [power,ite_mul]
  | succ m ih =>
      have H := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left
        (ih (n+1) j) (kernel_nonneg d R p hp s j))
      refine (hstep n s).trans (H.trans_eq ?_)
      simp only [mul_sum,power,sum_mul,Nat.add_assoc]
      rw [sum_comm]
      simp only [mul_assoc]
      rw [Nat.add_comm 1 m]

theorem actual_stopped_fourier_norm (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (J : Finset ℤ) (N : ℕ) (s : State K d) :
    ‖timedFourier ν J d R ω 0 s‖≤∑ j,power (kernel d R p) N s j*‖timedFourier ν J d R ω N j‖ := by
  simpa using stopped_norm_comparison p hp hm d R (label d J ω b) (fun n s e=>(label_unit d J ω b n s e).le)
    (timedFourier ν J d R ω) (timed_multifrequency_recurrence p A b ν hp hν d R hd ω hω J)
    0 N s

section FiniteLimit
variable {S X : Type*} [Fintype S] {l : Filter X} [l.NeBot]

theorem positive_landing_limit_comparison (w x : X→S→ℝ) (z : S→ℝ) (v : X→ℝ)
    (s : S) {M θ δ : ℝ} (hδ : 0<δ) (hM : ∀ j,z j≤M)
    (hw : ∀ᶠ n in l,(∀ j,0≤w n j) ∧ (∑ j,w n j)=1 ∧ δ≤w n s)
    (hx : ∀ j,Tendsto (x · j) l (𝓝 (z j))) (hv : Tendsto v l (𝓝 θ))
    (hV : ∀ᶠ n in l,v n≤∑ j,w n j*x n j) :
    M-(M-θ)/δ≤z s := by
  have hFix (n : X) (hn : (∀ j,0≤w n j) ∧ (∑ j,w n j)=1 ∧ δ≤w n s) :
      ∑ j,w n j*z j ≤ M-δ*(M-z s) := by
    have hGap := single_le_sum (s:=univ) (f:=fun j=>w n j*(M-z j))
      (fun j _=>mul_nonneg (hn.1 j) (sub_nonneg.mpr (hM j))) (mem_univ s)
    rw [show (∑ j,w n j*(M-z j))=M-∑ j,w n j*z j by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,hn.2.1,one_mul]] at hGap
    linarith only [hGap,mul_le_mul_of_nonneg_right hn.2.2 (sub_nonneg.mpr (hM s))]
  have hθ : θ≤M-δ*(M-z s) := by
    refine le_of_forall_pos_le_add (fun ε hε=>?_ )
    have hL : ∀ᶠ n in l,∀ j,x n j≤z j+ε :=
      eventually_all.mpr (fun j=>((hx j).eventually_lt_const (by linarith)).mono (fun n h=>h.le))
    refine le_of_tendsto hv ?_
    filter_upwards [hw,hV,hL] with n hn hV hL
    have H := sum_le_sum (s:=univ) fun j _=>mul_le_mul_of_nonneg_left (hL j) (hn.1 j)
    rw [show (∑ j,w n j*(z j+ε))=(∑ j,w n j*z j)+ε by
      simp only [mul_add,sum_add_distrib,←sum_mul,hn.2.1,one_mul]] at H
    linarith only [hV,H,hFix n hn]
  have hG : M-z s≤(M-θ)/δ :=
    (le_div_iff₀ hδ).mpr (by nlinarith only [hθ])
  linarith only [hG]

end FiniteLimit

#print axioms stopped_norm_comparison
#print axioms actual_stopped_fourier_norm
#print axioms positive_landing_limit_comparison
end PeakFlat.StoppedFourierDomination
