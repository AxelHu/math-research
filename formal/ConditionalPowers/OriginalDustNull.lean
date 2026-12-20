import ConditionalPowers.OriginalDustSource
import ConditionalPowers.OriginalDustAlignment
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal Pointwise
namespace ConditionalPowers.OriginalDustNull
open OriginalDustWords OriginalDustSource
/-- One genuine prefix overlap makes the attractor Lebesgue null, at the critical formal dimension where the sum of the disjoint lengths would have been one. -/
theorem zero {t:ℝ} {n:ℕ} (fail:¬Injective (OriginalDustSource.score t (n:=n))):volume (K t)=0:=by
  classical
  rw [Function.Injective] at fail
  push Not at fail
  obtain ⟨u,v,same,ne⟩:=fail
  let I:=Finset.univ.erase u
  let a:ℝ:=(4^n)⁻¹
  let H:=fun w:Word n => (a*(3*OriginalDustSource.score t w)) +ᵥ (a • K t)
  have ca:0<a:=by dsimp [a];positivity
  have sub:K t⊆⋃w∈I,H w:=by
    rintro _ ⟨x,rfl⟩
    have hx:πₜ t x∈H (wordAt n x):=by
      let z:=πₜ t (fun j=>x (n+j))
      refine ⟨a*z,⟨z,mem_range_self _,rfl⟩,?_⟩
      change a*(3*OriginalDustSource.score t (wordAt n x))+a*z=πₜ t x
      rw [←mul_add];dsimp [z];rw [←physical t x n];dsimp [a];field_simp
    by_cases eq:wordAt n x=u
    · have rel:H (wordAt n x)=H v:=by simp only [H,eq,same]
      exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨by simp [I,ne.symm],rel ▸ hx⟩⟩
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨by simp [I,eq],hx⟩⟩
  have vH (w:Word n):volume (H w)=ENNReal.ofReal a*volume (K t):=by
    dsimp only [H];rw [measure_vadd,Measure.addHaar_smul_of_nonneg volume ca.le,Module.finrank_self,pow_one]
  have bound:volume (K t)≤(I.card:ℝ≥0∞)*(ENNReal.ofReal a*volume (K t)):=by
    apply (measure_mono sub).trans
    simpa only [vH,Finset.sum_const,nsmul_eq_mul] using measure_biUnion_finset_le (μ:=volume) I H
  have cardW:Fintype.card (Word n)=4^n:=by simp [Word,Pair,Bit]
  have card:I.card<4^n:=by dsimp [I];rw [←cardW];exact Finset.card_erase_lt_of_mem (Finset.mem_univ u)
  have fin:volume (K t)≠∞:=(compact t).measure_lt_top.ne
  have finite:(I.card:ℝ≥0∞)*(ENNReal.ofReal a*volume (K t))≠∞:=ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin)
  have rl:=ENNReal.toReal_mono finite bound
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal ca.le] at rl
  by_contra nz
  have pos:=ENNReal.toReal_pos nz fin
  have le:1≤(I.card:ℝ)*a:=by apply (le_of_mul_le_mul_right _ pos);simpa only [one_mul,mul_assoc] using rl
  change 1≤(I.card:ℝ)*(4^n:ℝ)⁻¹ at le
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at le
  exact (not_le_of_gt (by exact_mod_cast card : (I.card:ℝ)<4^n)) le
/-- Upper semicontinuity of projected length comes from the actual common compact address space. -/
theorem opened (b:ℝ≥0∞):IsOpen {t:ℝ|volume (K t)<b}:=by
  rw [Metric.isOpen_iff];intro t ht
  have ev:∀ᶠ r:ℝ in 𝓝 0,volume (cthickening r (K t))<b:=(tendsto_measure_cthickening_of_isCompact (μ:=volume) (compact t)).eventually (gt_mem_nhds ht)
  have pp:∀ᶠ r:ℝ in 𝓝[>] 0,0<r:=self_mem_nhdsWithin
  obtain ⟨r,pr,small⟩:=(pp.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,pr,?_⟩
  intro s hs
  apply lt_of_le_of_lt (measure_mono ?_) small
  rintro _ ⟨x,rfl⟩
  exact mem_cthickening_of_dist_le _ _ r (K t) (mem_range_self x) ((by simpa [Real.dist_eq] using move s t x : dist (πₜ s x) (πₜ t x)≤dist s t).trans (mem_ball.mp hs).le)
#print axioms zero
#print axioms opened
end ConditionalPowers.OriginalDustNull
