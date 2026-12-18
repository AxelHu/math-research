import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! Uniformly positive probability of landing at one residual state
turns a near-global Fourier peak into a lower bound for that state. -/
noncomputable section
namespace PeakFlat.PeakComponentHeight
open Finset Filter Topology
variable {S : Type*} [Fintype S]

theorem component_lower_bound (w : S→ℝ) (z : S→ℂ) (s : S)
    (hw : ∀ i,0≤w i) (hm : ∑ i,w i=1)
    {M δ A : ℝ} (hM : ∀ i,‖z i‖≤M) (hδ : 0<δ) (hs : δ≤w s)
    (hA : A≤‖∑ i,(w i:ℂ)*z i‖) :
    M-(M-A)/δ ≤ ‖z s‖ := by
  classical
  have hTop : ‖∑ i,(w i:ℂ)*z i‖ ≤ ∑ i,w i*‖z i‖ := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw _)] using
      norm_sum_le (univ : Finset S) (fun i=>(w i:ℂ)*z i)
  have hgap : w s*(M-‖z s‖)≤∑ i,w i*(M-‖z i‖) :=
    single_le_sum (f:=fun i=>w i*(M-‖z i‖))
      (fun i _=>mul_nonneg (hw i) (sub_nonneg.mpr (hM i))) (mem_univ s)
  have hG : (∑ i,w i*(M-‖z i‖))=M-(∑ i,w i*‖z i‖) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hm,one_mul]
  have hd := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hM s))
  have H : δ*(M-‖z s‖)≤M-A := by rw [hG] at hgap; linarith only [hd,hgap,hA,hTop]
  have H' : M-‖z s‖≤(M-A)/δ := by
    rw [le_div_iff₀ hδ]
    simpa only [mul_comm] using H
  linarith

theorem component_height_at_limit {J : Type*} {l : Filter J} [l.NeBot]
    (w : J→S→ℝ) (z : J→S→ℂ) (s : S) {δ M θ η : ℝ} (hδ : 0<δ)
    (hW : ∀ᶠ j in l,(∀ i,0≤w j i) ∧ ∑ i,w j i=1)
    (hS : ∀ᶠ j in l,δ≤w j s) (hCap : ∀ᶠ j in l,∀ i,‖z j i‖≤M)
    (hMean : Tendsto (fun j=>‖∑ i,(w j i:ℂ)*z j i‖) l (𝓝 θ))
    (hTarget : Tendsto (fun j=>‖z j s‖) l (𝓝 η)) :
    M-(M-θ)/δ ≤ η := by
  have hMap : Tendsto (fun j=>M-(M-‖∑ i,(w j i:ℂ)*z j i‖)/δ) l (𝓝 (M-(M-θ)/δ)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub hMean).div_const δ)
  apply le_of_tendsto_of_tendsto hMap hTarget
  filter_upwards [hW,hS,hCap] with j hw hs hcap
  exact component_lower_bound (w j) (z j) s hw.1 hw.2 hcap hδ hs le_rfl

theorem common_peak_height (θ δ : ℝ) (e y : ℕ→ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hUpper : ∀ᶠ n in atTop,y n≤θ+e n)
    (hLower : ∀ᶠ n in atTop,θ+e n-((θ+e n)-θ)/δ≤y n) :
    Tendsto y atTop (𝓝 θ) := by
  have hU : Tendsto (fun n=>θ+e n) atTop (𝓝 θ) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have hL : Tendsto (fun n=>θ+e n-((θ+e n)-θ)/δ) atTop (𝓝 θ) := by
    simpa only [sub_self,zero_div,sub_zero] using hU.sub ((hU.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>θ) atTop (𝓝 θ))).div_const δ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU hLower hUpper

#print axioms component_height_at_limit
#print axioms common_peak_height
end PeakFlat.PeakComponentHeight
