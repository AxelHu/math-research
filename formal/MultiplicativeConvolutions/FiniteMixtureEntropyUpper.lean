import MultiplicativeConvolutions.FiniteEntropyConditioning
import MultiplicativeConvolutions.FiniteEntropyComparison
import MultiplicativeConvolutions.FiniteEntropyCapacity
import MultiplicativeConvolutions.FiniteReportEntropy

/-! A finite revealed word costs at most the log of the number of its
possible values, even when the conditional word law depends upon it.
Zero-probability rows need no positivity or chosen regular version. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteMixtureEntropyUpper
open Finset
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyCapacity
open MultiplicativeConvolutions.FiniteReportEntropy
open scoped Classical
variable {Z W A : Type*} [Fintype Z] [Fintype W] [Fintype A]

theorem entropy_mixture_upper (p : Z→ℝ) (hp : ∀ z,0≤p z) (h1 : ∑ z,p z=1)
    (q : Z→A→ℝ) (hq : ∀ z a,0≤q z a) (hq1 : ∀ z,∑ a,q z a=1) :
    entropy (fun a=>∑ z,p z*q z a)≤Real.log (Fintype.card Z)+∑ z,p z*entropy (q z) := by
  let j (z : Z) (a : A) := p z*q z a
  have hj (z a) : 0≤j z a := mul_nonneg (hp _) (hq _ _)
  have hm : marginal j=p := by funext z;unfold marginal j;rw [←Finset.mul_sum,hq1,mul_one]
  have hc (z : Z) : p z*entropy (FiniteEntropyChain.cond j z)=p z*entropy (q z) := by
    by_cases he : p z=0
    · rw [he,zero_mul,zero_mul]
    · have hh : FiniteEntropyChain.cond j z=q z := by
        funext a;unfold FiniteEntropyChain.cond;rw [hm];exact mul_div_cancel_left₀ (q z a) he
      rw [hh]
  have h := entropy_marginal_le_joint (fun a z=>j z a) (fun a z=>hj z a)
  rw [flipped_joint_entropy_eq,entropy_joint_chain j hj,hm] at h
  simp_rw [hc] at h
  refine h.trans (add_le_add_left ?_ _)
  simpa only [Finset.card_univ] using entropy_le_log_supported p hp h1 Finset.univ (fun z hz=>by simp at hz)

theorem report_mixture_upper (p : Z→ℝ) (hp : ∀ z,0≤p z) (h1 : ∑ z,p z=1)
    (q : Z→W→ℝ) (hq : ∀ z w,0≤q z w) (hq1 : ∀ z,∑ w,q z w=1)
    (F : W→A) :
    H (fun w=>∑ z,p z*q z w) F≤Real.log (Fintype.card Z)+∑ z,p z*H (q z) F := by
  have hmass (a : A) : mass (fun w=>∑ z,p z*q z w) F a=∑ z,p z*mass (q z) F a := by
    unfold mass;rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
  simp only [H_finite]
  rw [funext hmass]
  exact entropy_mixture_upper p hp h1 (fun z=>mass (q z) F) (fun z a=>Finset.sum_nonneg fun w _=>hq z w)
    (fun z=>(mass_sum _ _).trans (hq1 z))
theorem arbitrary_report_mixture_upper {B : Type*} (p : Z→ℝ) (hp : ∀ z,0≤p z) (h1 : ∑ z,p z=1)
    (q : Z→W→ℝ) (hq : ∀ z w,0≤q z w) (hq1 : ∀ z,∑ w,q z w=1)
    (F : W→B) :
    H (fun w=>∑ z,p z*q z w) F≤Real.log (Fintype.card Z)+∑ z,p z*H (q z) F := by
  simpa only [H_restrict] using report_mixture_upper p hp h1 q hq hq1 (restricted F)
end MultiplicativeConvolutions.FiniteMixtureEntropyUpper
