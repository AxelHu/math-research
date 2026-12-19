import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Sharp entropy loss from the logarithmic product barrier used in
the lower Fourier-peak argument. The finite distribution consists
only of cells carrying positive mass. -/
noncomputable section
namespace PeakFlat.EntropyBarrier
open Real Set Finset

theorem log_one_add_lower {x : ℝ} (hx : |x|≤1/2) :
    x-x^2≤log (1+x) := by
  let F (u : ℝ) := log (1+u)-u+u^2
  have hD (u : ℝ) (hu : -(1/2:ℝ)≤u) :
      HasDerivAt F ((1+u)⁻¹-1+2*u) u := by
    have H₀ : HasDerivAt (fun v:ℝ=>1+v) 1 u :=
      by simpa only [Pi.add_apply,zero_add,id_eq] using (hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)
    have H₁ := H₀.log (show 1+u≠0 by linarith only [hu])
    have H₂ := (H₁.sub (hasDerivAt_id u)).add ((hasDerivAt_id u).pow 2)
    convert H₂ using 1
    simp
  have hDformula (u : ℝ) (hu : -(1/2:ℝ)≤u) :
      (1+u)⁻¹-1+2*u=u*(1+2*u)/(1+u) := by
    have H : 1+u≠0 := by linarith only [hu]
    field_simp
    ring
  have hF₀ : F 0=0 := by simp [F]
  have hF : 0≤F x := by
    by_cases h : 0≤x
    · have hm : MonotoneOn F (Set.Icc (0:ℝ) (1/2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro u hu
          exact (hD u (by linarith only [hu.1])).continuousAt.continuousWithinAt
        · intro u hu
          have H : u∈Set.Icc (0:ℝ) (1/2) := interior_subset hu
          exact (hD u (by linarith only [H.1])).differentiableAt.differentiableWithinAt
        · intro u hu
          have H : u∈Set.Icc (0:ℝ) (1/2) := interior_subset hu
          have H₀ : -(1/2:ℝ)≤u := by linarith only [H.1]
          rw [(hD u H₀).deriv,hDformula u H₀]
          exact div_nonneg (mul_nonneg H.1 (by linarith only [H.1])) (by linarith only [H.1])
      simpa only [hF₀] using hm (show (0:ℝ)∈Set.Icc 0 (1/2) by norm_num)
        ⟨h,(abs_le.mp hx).2⟩ h
    · have hm : AntitoneOn F (Set.Icc (-(1/2:ℝ)) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · intro u hu
          exact (hD u hu.1).continuousAt.continuousWithinAt
        · intro u hu
          have H : u∈Set.Icc (-(1/2:ℝ)) 0 := interior_subset hu
          exact (hD u H.1).differentiableAt.differentiableWithinAt
        · intro u hu
          have H : u∈Set.Icc (-(1/2:ℝ)) 0 := interior_subset hu
          rw [(hD u H.1).deriv,hDformula u H.1]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg H.2 (by linarith only [H.1])) (by linarith only [H.1])
      have h' := le_of_not_ge h
      simpa only [hF₀] using hm ⟨(abs_le.mp hx).1,h'⟩
        (show (0:ℝ)∈Set.Icc (-(1/2:ℝ)) 0 by norm_num) h'
  unfold F at hF
  linarith only [hF]

variable {I J : Type*}

def entropy (B : Finset I) (p : I→ℝ) : ℝ := -∑ i∈B,p i*log (p i)

theorem finite_entropy_against_positive_test (B : Finset I) (p F : I→ℝ)
    (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1) (hF : ∀ i∈B,0<F i) :
    entropy B p+(∑ i∈B,p i*log (F i))≤log (∑ i∈B,F i) := by
  let S := ∑ i∈B,F i
  have hn : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hm
    exact zero_ne_one hm
  have hS : 0<S := Finset.sum_pos (fun i hi=>hF i hi) hn
  have hi (i : I) (h : i∈B) :
      p i*log (F i)-p i*log S-p i*log (p i)≤F i/S-p i := by
    have hden : 0<S*p i := mul_pos hS (hp i h)
    have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hF i h) hden)) (hp i h).le
    rw [log_div (hF i h).ne' hden.ne',log_mul hS.ne' (hp i h).ne'] at H
    have e : p i*(F i/(S*p i)-1)=F i/S-p i := by
      field_simp [hS.ne',(hp i h).ne']
    rw [e] at H
    linarith only [H]
  have H := Finset.sum_le_sum hi
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_mul,hm,one_mul] at H
  change (∑ i∈B,p i*log (F i))-log S-(∑ i∈B,p i*log (p i))≤S/S-1 at H
  rw [div_self hS.ne',sub_self] at H
  change -(∑ i∈B,p i*log (p i))+(∑ i∈B,p i*log (F i))≤log S
  linarith only [H]

theorem logarithmic_mode_lower (B : Finset I) (p u : I→ℝ)
    (hp : ∀ i∈B,0≤p i) (hm : ∑ i∈B,p i=1)
    (hu : ∀ i∈B,|u i|≤1) {β m : ℝ} (hβ : 0≤β) (hβ' : β≤1/2)
    (hmean : m≤∑ i∈B,p i*u i) :
    β*m-β^2≤∑ i∈B,p i*log (1+β*u i) := by
  have hi (i : I) (h : i∈B) : β*u i-β^2≤log (1+β*u i) := by
    have hA : |β*u i|≤β := by
      rw [abs_mul,abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_left (hu i h) hβ).trans_eq (mul_one β)
    have H := log_one_add_lower (hA.trans hβ')
    have hsq : (β*u i)^2≤β^2 := by
      rw [←sq_abs (β*u i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hA 2
    linarith only [H,hsq]
  have HH : (∑ i∈B,p i*(β*u i-β^2))≤∑ i∈B,p i*log (1+β*u i) :=
    Finset.sum_le_sum fun i h=>mul_le_mul_of_nonneg_left (hi i h) (hp i h)
  have e : (∑ i∈B,p i*(β*u i-β^2))=β*(∑ i∈B,p i*u i)-β^2 := by
    simp_rw [mul_sub,show ∀ r s : ℝ,r*(β*s)=β*(r*s) from fun _ _=>by ring]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hm,one_mul]
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hmean hβ) _).trans (e ▸ HH)

def barrier (L : Finset J) (u : J→I→ℝ) (β : ℝ) (i : I) :=
  ∏ j∈L,(1+β*u j i)

theorem finite_peak_entropy_bound (B : Finset I) (L : Finset J) (p : I→ℝ)
    (u : J→I→ℝ) (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1)
    (hu : ∀ j∈L,∀ i∈B,|u j i|≤1) {γ M : ℝ} (hγ : 0≤γ) (hγ' : γ≤1)
    (hPeak : ∀ j∈L,γ/2≤∑ i∈B,p i*u j i)
    (hM : ∑ i∈B,barrier L u (γ/4) i≤M) :
    entropy B p≤log M-(L.card:ℝ)*γ^2/16 := by
  let β := γ/4
  have hβ : 0≤β := by dsimp only [β]; positivity
  have hβ' : β≤1/2 := by dsimp only [β]; linarith only [hγ']
  have hFactor (i : I) (hi : i∈B) (j : J) (hj : j∈L) : 0<1+β*u j i := by
    have H := (abs_le.mp (hu j hj i hi)).1
    have H' := mul_le_mul_of_nonneg_left H hβ
    linarith only [hβ',H']
  have hBar (i : I) (hi : i∈B) : 0<barrier L u β i :=
    Finset.prod_pos (fun j hj=>hFactor i hi j hj)
  have hLog (i : I) (hi : i∈B) : log (barrier L u β i)=∑ j∈L, log (1+β*u j i) := by
    unfold barrier
    exact log_prod (fun j hj=>(hFactor i hi j hj).ne')
  have hSum : (∑ i∈B,p i*log (barrier L u β i))=
      ∑ j∈L,∑ i∈B,p i*log (1+β*u j i) := by
    calc
      _ = ∑ i∈B,∑ j∈L,p i*log (1+β*u j i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hLog i hi,Finset.mul_sum]
      _ = _ := Finset.sum_comm
  have HH : (L.card:ℝ)*γ^2/16≤∑ i∈B,p i*log (barrier L u β i) := by
    rw [hSum]
    have H := Finset.sum_le_sum (s:=L) (f:=fun _=>γ^2/16) (g:=fun j=>∑ i∈B,p i*log (1+β*u j i))
      (fun j hj=>by
        have H := logarithmic_mode_lower B p (u j) (fun i hi=>(hp i hi).le) hm
          (hu j hj) hβ hβ' (hPeak j hj)
        have E : β*(γ/2)-β^2=γ^2/16 := by unfold β; ring
        rwa [E] at H)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_div_assoc] using H
  have H := finite_entropy_against_positive_test B p (barrier L u β) hp hm hBar
  have hB : B.Nonempty := by
    by_contra H
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty] at hm
    exact zero_ne_one hm
  have hS : 0<∑ i∈B,barrier L u β i := Finset.sum_pos (fun i hi=>hBar i hi) hB
  have hLogM := log_le_log hS hM
  linarith only [H,HH,hLogM]

#print axioms log_one_add_lower
#print axioms finite_entropy_against_positive_test
#print axioms logarithmic_mode_lower
#print axioms finite_peak_entropy_bound
end PeakFlat.EntropyBarrier
