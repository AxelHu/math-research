import ConditionalPowers.FiniteGaussianSum
import ConditionalPowers.CopyCutoffChoice
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Real Finset
open scoped ENNReal NNReal RealInnerProductSpace
namespace ConditionalPowers.UniformCopyStep
open ActualCopyTest FiniteGaussianSum NormalizedCopies
def beta (d:ℕ) (D:ℝ):ℝ:=1/(2*D^2*(d:ℝ))
def rate (d:ℕ) (D ε:ℝ):ℝ:=(beta d D/4)*ε/d
def cost (d:ℕ) (D κ ε m:ℝ):ℝ:=
  let a:=rate d D ε
  let θ:=1-ε/d
  let A:=exp (Real.pi^2)*((1/(4*κ))^((d:ℝ)/2)+2^((d:ℝ)/2))
  let B:=3^d*(1+2*m)^d*A/(1-exp (-a*m^2)*2^d)
  max (1+2*(d:ℝ)) (B^θ*(1+2*(d:ℝ))^(1-θ))

theorem shell (d:ℕ) (D ε:ℝ) (hd:0<d) (hD:0<D) (hε:0<ε) :
    0<rate d D ε ∧ ∃ m:ℝ,0<m ∧ exp (-(rate d D ε)*m^2)*2^d<1 := by
  have ha:0<rate d D ε:=by dsimp [rate,beta];positivity
  let K:ℝ:=2^d
  have hK:1≤K:=one_le_pow₀ (by norm_num)
  have hp:0<(log K+1)/rate d D ε:=div_pos (by linarith [log_nonneg hK]) ha
  let m:=sqrt ((log K+1)/rate d D ε)
  have hm:0<m:=sqrt_pos.mpr hp
  refine ⟨ha,m,hm,?_⟩
  have he:-(rate d D ε)*m^2= -1-log K:=by dsimp [m];rw [sq_sqrt hp.le];field_simp;ring
  change exp _*K<1
  rw [he,exp_sub,exp_log (zero_lt_one.trans_le hK),div_mul_cancel₀ _ (zero_lt_one.trans_le hK).ne']
  exact exp_lt_one_iff.mpr (by norm_num)

/-- Finite Gaussian potential inequality with the same C,a for *every*
allowed fraction of the time step and every allowed copy count. The rare
cell and the individual copy laws do not occur in those constants. -/
theorem step {I V:Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (d:ℕ) (hd:Module.finrank ℝ V=d) (hd':0<d)
    (D κ ε m:ℝ) (hD:0<D) (hκ:0<κ) (hε:0<ε) (hεd:ε≤d) (hm:0<m) (hGeo:exp (-(rate d D ε)*m^2)*2^d<1)
    (s:ℝ≥0) (hs:0<s) (hs₂:(s:ℝ)^2≤ε/(4*(d:ℝ)))
    (R:ℝ) (hR:0≤R) (hFreq:exp (-((s:ℝ)^2/2)*R^2)≤(s:ℝ)^d)
    (q:ℕ) (hq:0<q) (hcopy:4*R*D≤sqrt (q:ℝ)) (p:Fin q→I→ℝ) (z:Fin q→I→V)
    (hp:∀ j i,0≤p j i) (h1:∀ j,∑ i,p j i=1) (hZ:∀ j i,‖z j i‖≤D)
    (hmean:∀ ξ:V,∀ j,∑ i,p j i*⟪ξ,z j i⟫=0) (G:Finset (Fin q))
    (hvar:∀ ξ:V,∀ j∈G,κ*‖ξ‖^2≤∑ i,p j i*⟪ξ,z j i⟫^2) (y:V) :
    let a:=rate d D ε
    (∑ w:Fin q→I,(∏ j,p j (w j))*exp (-a*dist y (normalizedPosition z w)^2/(s:ℝ)^2))≤
      cost d D κ ε m*(if (q:ℝ)/2≤G.card then (s:ℝ)^((d:ℝ)-ε) else 1)*exp (-a*‖y‖^2) := by
  intro a
  letI : MeasurableSpace V:=borel V
  letI : BorelSpace V:=⟨rfl⟩
  let b:OrthonormalBasis (Fin d) ℝ V:=(stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  letI : Nonempty (Fin d):=⟨⟨0,hd'⟩⟩
  have hq':0<(Fintype.card (Fin q):ℝ):=by simpa only [Fintype.card_fin] using (Nat.cast_pos.mpr hq : 0<(q:ℝ))
  have hI:=atomic_positive_integral (fun w:Fin q→I=>∏ j,p j (w j)) (fun w=>prod_nonneg (fun j _=>hp j _))
    (normalizedPosition z) (fun x=>exp (-a*dist y x^2/(s:ℝ)^2)) (fun _=>(exp_pos _).le)
  have hK:(1+2*(d:ℝ))≤cost d D κ ε m:=le_max_left ..
  have hK':0≤cost d D κ ε m:=(by positivity:0≤1+2*(d:ℝ)).trans hK
  have hrhs:0≤cost d D κ ε m*(if (q:ℝ)/2≤G.card then (s:ℝ)^((d:ℝ)-ε) else 1)*exp (-a*‖y‖^2):=by split <;> positivity
  apply (ENNReal.ofReal_le_ofReal_iff hrhs).mp
  rw [←hI]
  by_cases hg:(q:ℝ)/2≤G.card
  · rw [if_pos hg]
    have H:=actual_copy_test p z hp h1 b G hq' (by simpa only [Fintype.card_fin] using hg)
      R κ D m ε hR hκ hD hm hZ (by simpa only [Fintype.card_fin] using hcopy) hmean (fun ξ _=>hvar ξ) hε (by simpa only [hd] using hεd)
    simp only [hd] at H
    refine (H hGeo s hs hs₂ hFreq y).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by positivity) _)) (exp_pos _).le
  · rw [if_neg hg,mul_one]
    have hβ:0<beta d D:=by dsimp [beta];positivity
    have hs₀:0<(s:ℝ):=by exact_mod_cast hs
    have hrate:a≤beta d D/4:=by
      dsimp only [a,rate];apply (div_le_iff₀ (Nat.cast_pos.mpr hd')).mpr
      exact mul_le_mul_of_nonneg_left hεd (by positivity)
    have hscale:beta d D≤a/(s:ℝ)^2:=by
      apply (le_div_iff₀ (sq_pos_of_pos hs₀)).mpr
      refine (mul_le_mul_of_nonneg_left hs₂ hβ.le).trans_eq ?_
      dsimp only [a,rate];ring
    have H:=actual_copy_test_no_gain p z hp h1 b hq' D hD hZ hmean s a (by dsimp [a,rate];positivity) y
    simp only [hd] at H
    exact (H hscale hrate).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (exp_pos _).le))
#print axioms shell
#print axioms step
end ConditionalPowers.UniformCopyStep
