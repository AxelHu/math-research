import ConditionalPowers.UniformCopyStep
import Mathlib.Tactic
noncomputable section
open Real Filter Topology
namespace ConditionalPowers.BlockSmoothingChoice
open UniformCopyStep
/-- Choose the time block only after fixing the Gaussian constants,
then enough independent copies. No parameter depends on M, the cell,
a history, or its kernel orientation. -/
theorem choose (d:ℕ) (hd:0<d) (D J ε η κ:ℝ) (hD:0<D) (hJ:0<J) (hε:0<ε) (hη:0<η) (hκ:0<κ) :
    ∃ m:ℝ,0<m ∧ exp (-rate d D ε*m^2)*2^d<1 ∧
    ∃ h:ℕ,0<h ∧
      let u:=(h:ℝ)*J
      let s:=exp (-u)
      (D*s)^2≤κ ∧ s^2≤ε/(4*(d:ℝ)) ∧ log (cost d D κ ε m)/u<η/4 ∧
      ∃ R:ℝ,0≤R ∧ exp (-(s^2/2)*R^2)≤s^d ∧ ∃ q:ℕ,0<q ∧ 4*R*D≤sqrt (q:ℝ) := by
  obtain ⟨_,m,hm,hgeo⟩:=shell d D ε hd hD hε
  refine ⟨m,hm,hgeo,?_⟩
  let C:=cost d D κ ε m
  have ht:Tendsto (fun h:ℕ=>(h:ℝ)*J) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_mul_const hJ
  have hs:Tendsto (fun h:ℕ=>exp (-((h:ℝ)*J))) atTop (𝓝 0):=tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hss:Tendsto (fun h:ℕ=>(exp (-((h:ℝ)*J)))^2) atTop (𝓝 0):=by simpa using hs.pow 2
  have hDss:Tendsto (fun h:ℕ=>(D*exp (-((h:ℝ)*J)))^2) atTop (𝓝 0):=by simpa using (hs.const_mul D).pow 2
  obtain ⟨h,hpos,hres,hscale,hcost⟩:=((eventually_gt_atTop (0:ℕ)).and
    ((hDss.eventually_le_const hκ).and ((hss.eventually_le_const (div_pos hε (by positivity):0<ε/(4*(d:ℝ)))).and
      (ht.eventually_gt_atTop (4*log C/η))))).exists
  have hl:log C/((h:ℝ)*J)<η/4:=by
    apply (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hpos) hJ)).mpr
    have H:=(div_lt_iff₀ hη).mp hcost;linarith
  obtain ⟨R,hR,hfreq,q,hq,hcopy⟩:=CopyCutoffChoice.copy_cutoff_choice (D:=D) (exp_pos (-((h:ℝ)*J))) d
  exact ⟨h,hpos,hres,hscale,hl,R,hR,hfreq,q,hq,hcopy q le_rfl⟩
#print axioms choose
end ConditionalPowers.BlockSmoothingChoice
