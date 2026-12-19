import ConditionalPowers.OriginalWindowCriterion
import ConditionalPowers.OriginalRationalWindows
import ConditionalPowers.OriginalStopScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace ConditionalPowers.OriginalOuterScales
open TubeGridLabels WindowLayer WindowIteration CylinderGain
/-- The finite scales are chosen before frequency and parameter. Local
Taylor radii eventually lie in the prescribed rectangle, and every
inner-scale gain and the omitted mass pay the same outer power. -/
theorem select {b:ℕ} (ν:Measure (E b)) [IsFiniteMeasure ν] (L:ℕ) (hL:0<L) (δ r D:ℝ) (hδ:0<δ) (hr:0<r)
    (c₀ c₁ K:ℝ) (hc₀:0<c₀) (hc₁:0<c₁) (hK:0≤K)
    (M H E':ℝ≥0∞) (hM:M<∞) (hH:H<∞) (hE:E'<∞)
    (cost:ℕ→ℚ→E b→ℝ≥0∞) (meas:∀ (n:ℕ) (u:ℚ),0<(u:ℝ) → (u:ℝ)<1/2 → AEMeasurable (cost n u) ν)
    (cap:∀ (n:ℕ) (u:ℚ),0<(u:ℝ) → (u:ℝ)<1/2 → ∀ x,cost n u x≤M)
    (win:∀ S:ℝ,2≤S → ∃ (a:ℕ→Layer b) (B:Set (E b)),
      ν=(∑ i∈Finset.range L,total (a i))+ν.restrict B ∧ (∑ i∈Finset.range L,weight (a i))≤(L:ℝ≥0∞) ∧
      ν.real B≤K*S^(-c₀) ∧ ∀ i<L,∀ j∈(a i).keys,∀ n:ℕ,∀ u:ℚ,0<(u:ℝ) → (u:ℝ)<1/2 →
        let A:ℝ:=2^n
        scale S i=A^((u:ℝ)/2) → exp (-(time n u))*D<r →
        (∫⁻ x,cost n u x ∂(a i).law j)≤H*ENNReal.ofReal ((scale S i)^(-c₁))+E'*ENNReal.ofReal (A^(-(1-2*(u:ℝ))))):
    ∃ c:ℝ,0<c ∧ ∃ U:Finset ℚ,(∀ u∈U,0<(u:ℝ) ∧ (u:ℝ)<1/2 ∧ (u:ℝ)<δ) ∧
      ∀ᵐ x ∂ν,∀ᶠ n:ℕ in atTop,∃ u∈U,cost n u x≤((2:ℝ≥0∞)^n)^(-c):=by
  classical
  letI:Nonempty (Fin L):=⟨⟨0,hL⟩⟩
  obtain ⟨v,hv,u,hu,hscale,_⟩:=OriginalRationalWindows.choose L δ hδ
  let u':Fin L→ℚ:=fun i=>u i
  have hu' (i:Fin L):0<(u' i:ℝ) ∧ (u' i:ℝ)<1/2 ∧ (u' i:ℝ)<δ:=by
    have e:=hu i i.isLt.le;exact ⟨by exact_mod_cast e.1,e.2⟩
  have hv':0<(v:ℝ):=by exact_mod_cast hv
  obtain ⟨c,hc,rate⟩:=OriginalStopScale.budget (fun i:Fin L=>(u' i:ℝ)) (fun i=>⟨(hu' i).1,(hu' i).2.1⟩) v c₀ c₁ hv' hc₀ hc₁
  let A:=fun n:ℕ=>(2:ℝ)^n
  have top:Tendsto A atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have late:∀ᶠ n:ℕ in atTop,2≤(A n)^(v:ℝ):=((tendsto_rpow_atTop hv').comp top).eventually (eventually_ge_atTop 2)
  have small:∀ᶠ n:ℕ in atTop,∀ i:Fin L,exp (-(time n (u' i)))*D<r:=by
    apply eventually_all.mpr;intro i
    have one:0<1-(u' i:ℝ):=by linarith [(hu' i).2.1]
    have lim₁:Tendsto (fun n:ℕ=>(A n)^(-(1-(u' i:ℝ)))) atTop (𝓝 0):=(tendsto_rpow_neg_atTop one).comp top
    have lim₁':Tendsto (fun n:ℕ=>(A n)^(-(1-(u' i:ℝ)))*D) atTop (𝓝 0):=by simpa only [zero_mul] using lim₁.mul_const D
    apply (lim₁'.eventually_lt_const hr).mono;intro n hn
    have id:exp (-(time n (u' i)))=(A n)^(-(1-(u' i:ℝ))):=by
      rw [Real.rpow_def_of_pos (show 0<A n by dsimp [A];positivity)]
      congr 1;dsimp only [A,time];rw [log_pow];ring
    rwa [id]
  have big (n:ℕ):ENNReal.ofReal ((A n)^(-c))=((2:ℝ≥0∞)^n)^(-c):=by
    rw [←ENNReal.ofReal_rpow_of_pos (show 0<A n by dsimp [A];positivity)]
    change (ENNReal.ofReal ((2:ℝ)^n))^(-c)=_;rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ))];norm_num
  have ae:=OriginalWindowCriterion.ae_stop ν (fun n i=>cost n (u' i)) M (H+E') (ENNReal.ofReal K) hM (ENNReal.add_lt_top.mpr ⟨hH,hE⟩) ENNReal.ofReal_lt_top c hc (fun n i=>meas n _ (hu' i).1 (hu' i).2.1) (fun n i=>cap n _ (hu' i).1 (hu' i).2.1) (by
    filter_upwards [late,small] with n hn hn'
    obtain ⟨a,B,dec,l,loss,f⟩:=win _ hn
    have hA:1≤A n:=one_le_pow₀ (by norm_num)
    obtain ⟨loss',gain⟩:=rate (A n) hA
    refine ⟨a,B,dec,l,?_,?_⟩
    · rw [←big,←ENNReal.ofReal_mul hK,←ofReal_measureReal (μ:=ν) (s:=B)]
      exact ENNReal.ofReal_le_ofReal (loss.trans (mul_le_mul_of_nonneg_left loss' hK))
    · intro i j hj
      have scale':scale ((A n)^(v:ℝ)) i=(A n)^((u' i:ℝ)/2):=hscale (A n) (zero_lt_one.trans_le hA) i
      have step:=f i i.isLt j hj n (u' i) (hu' i).1 (hu' i).2.1 scale' (hn' i)
      rw [scale'] at step;rw [←big,add_mul]
      exact step.trans (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal (gain i).1) _) (mul_le_mul_right (ENNReal.ofReal_le_ofReal (gain i).2) _)))
  refine ⟨c/2,half_pos hc,Finset.univ.image u',?_,?_⟩
  · intro v hv;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv;exact hu' i
  · exact ae.mono fun x hx=>hx.mono fun n hn=>by obtain ⟨i,hi⟩:=hn;exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩
#print axioms select
end ConditionalPowers.OriginalOuterScales
