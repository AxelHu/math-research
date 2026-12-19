import ConditionalPowers.OriginalDeterminantalDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped ENNReal BigOperators
namespace ConditionalPowers.OriginalAffineRankDimension
open OriginalDeterminantalDimension
variable {ι E P:Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
attribute [local instance] Classical.propDecidable
/-- Pull the full determinantal codimension back to the actual parameter
space of a surjective affine matrix family. The untested directions in
the kernel are free. This is a bound on the preimage, not merely on the
image of the restricted matrices. -/
theorem bound (L:P→L[ℝ](ι→E)) (sur:Surjective L) (A:ι→E) (u:ℕ)
    (hn:u≤Fintype.card ι) (hv:u≤Module.finrank ℝ E):
    dimH {x:P | rowRank (A+L x)≤u} ≤ ((Module.finrank ℝ P-(Fintype.card ι-u)*(Module.finrank ℝ E-u):ℕ):ℝ≥0∞):=by
  classical
  obtain ⟨R,hR⟩:=L.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let R':=(R:(ι→E)→ₗ[ℝ]P).toContinuousLinearMap
  have right (y:ι→E): L (R' y)=y:=LinearMap.congr_fun hR y
  let T:={J:Set ι // Fintype.card J≤u}
  let B (j:T) (p: L.ker × Data j.val E):P:=p.1.val+R' (chart j.val p.2-A)
  have cover:{x:P | rowRank (A+L x)≤u}⊆⋃ j:T,range (B j):=by
    intro x hx
    obtain ⟨J,eq,⟨v,e⟩⟩:=parameterize (A+L x)
    let j:T:=⟨J,eq ▸ hx⟩
    have h:x-R' (L x)∈L.ker:=by change L (_-_) = 0;rw [map_sub,right,sub_self]
    refine mem_iUnion.mpr ⟨j,⟨(⟨_,h⟩,v),?_⟩⟩
    change (x-R' (L x))+R' (chart J v-A)=x
    rw [e,add_sub_cancel_left,sub_add_cancel]
  refine (dimH_mono cover).trans ?_;rw [dimH_iUnion]; apply iSup_le;intro j
  have sm:ContDiff ℝ 1 (B j):=by
    have ha:ContDiff ℝ 1 (fun p:L.ker×Data j.val E=>R' (chart j.val p.2-A)):=
      R'.contDiff.comp (((smooth j.val).comp contDiff_snd).sub contDiff_const)
    exact (L.ker.subtypeL.contDiff.comp contDiff_fst).add ha
  apply sm.dimH_range_le.trans
  rw [Module.finrank_prod]
  change (((Module.finrank ℝ L.ker + Module.finrank ℝ ((j.val→E)×(((j.val)ᶜ:Set ι)→j.val→ℝ))):ℕ):ℝ≥0∞)≤_
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  simp only [Module.finrank_pi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_compl_set]
  apply Nat.cast_le.mpr
  let r:=Fintype.card j.val
  let n:=Fintype.card ι
  let v:=Module.finrank ℝ E
  have ru:r≤u:=j.property
  have rn:r≤n:=ru.trans hn
  have rv:r≤v:=ru.trans hv
  have h₁:n-r+r=n:=Nat.sub_add_cancel rn
  have h₂:v-r+r=v:=Nat.sub_add_cancel rv
  have eq:r*v+(n-r)*r+(n-r)*(v-r)=n*v:=by
    calc
      _ = r*v+(n-r)*(v-r+r) := by ring
      _ = (n-r+r)*v := by rw [h₂];ring
      _ = n*v := by rw [h₁]
  have h:(n-u)*(v-u)≤(n-r)*(v-r):=Nat.mul_le_mul (Nat.sub_le_sub_left ru _) (Nat.sub_le_sub_left ru _)
  have dim:=L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi_fintype] at dim
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at dim
  change n*v+Module.finrank ℝ L.ker=Module.finrank ℝ P at dim
  change Module.finrank ℝ L.ker+(r*v+(n-r)*r)≤Module.finrank ℝ P-(n-u)*(v-u)
  omega
#print axioms bound
end ConditionalPowers.OriginalAffineRankDimension
