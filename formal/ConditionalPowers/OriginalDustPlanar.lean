import ConditionalPowers.OriginalDustIFS
import Mathlib.Tactic
noncomputable section
open Set Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustPlanar
open OriginalDustWords OriginalDustSource OriginalDustBlocks OriginalDustIFS
def P (x:Omega):ℝ×ℝ:=(OriginalCantorCoding.code (1/4) (fun i=>(x i).1),OriginalCantorCoding.code (1/4) (fun i=>(x i).2))
def D:Set (ℝ×ℝ):=range P
def μ:Measure (ℝ×ℝ):=ω.map P
def proj (t:ℝ) (z:ℝ×ℝ):ℝ:=z.1+t*z.2
def step (a:Pair) (z:ℝ×ℝ):ℝ×ℝ:=((3*a.1.val+z.1)/4,(3*a.2.val+z.2)/4)
theorem continuousP:Continuous P:=by
  have f:=OriginalCantorCoding.continuous (by norm_num:0≤(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1)
  exact (f.comp (continuous_pi fun i=>continuous_fst.comp (continuous_apply i))).prodMk (f.comp (continuous_pi fun i=>continuous_snd.comp (continuous_apply i)))
theorem project (t:ℝ):K t=proj t '' D ∧ law t=μ.map (proj t):=by
  have c:Continuous (proj t):=continuous_fst.add (continuous_const.mul continuous_snd)
  exact ⟨range_comp (proj t) P,by rw [μ,Measure.map_map c.measurable continuousP.measurable];rfl⟩
theorem branch (a:Pair) (x:Omega):P (prepend a x)=step a (P x):=by
  have c:=OriginalCantorCoding.recur (by norm_num:0≤(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1)
  apply Prod.ext
  · change OriginalCantorCoding.code _ (fun i=>(prepend a x i).1)=_
    rw [c];change (1-(1/4:ℝ))*(a.1.val:ℝ)+(1/4)*(P x).1=(3*a.1.val+(P x).1)/4;ring
  · change OriginalCantorCoding.code _ (fun i=>(prepend a x i).2)=_
    rw [c];change (1-(1/4:ℝ))*(a.2.val:ℝ)+(1/4)*(P x).2=(3*a.2.val+(P x).2)/4;ring
theorem split:D=⋃ a:Pair,step a '' D:=by
  ext y;constructor
  · rintro ⟨x,rfl⟩
    have e:prepend (x 0) (drop 1 x)=x:=by funext i;cases i with
      | zero=>rfl
      | succ i=>change x (1+i)=x (i+1);rw [Nat.add_comm]
    exact mem_iUnion.mpr ⟨x 0,⟨_,mem_range_self (drop 1 x),by rw [←branch,e]⟩⟩
  · intro h;obtain ⟨a,z,⟨x,rfl⟩,rfl⟩:=mem_iUnion.mp h
    rw [←branch];exact mem_range_self _
/-- The four original planar pieces, in contrast to their real projections, are pairwise disjoint. -/
theorem separate {a b:Pair} (ne:a≠b):Disjoint (step a '' D) (step b '' D):=by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ ⟨_,⟨y,rfl⟩,same⟩
  have bound:=OriginalCantorCoding.bounds (by norm_num:0≤(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1)
  have digit (i j:Bit) (u v:ℝ) (hu:0≤u ∧ u≤1) (hv:0≤v ∧ v≤1) (h:(3*i.val+u)/4=(3*j.val+v)/4):i=j:=by
    fin_cases i <;>fin_cases j <;>norm_num at h ⊢ <;>linarith [hu.1,hu.2,hv.1,hv.2]
  apply ne
  exact Prod.ext (digit _ _ _ _ (bound _) (bound _) (congrArg Prod.fst same.symm)) (digit _ _ _ _ (bound _) (bound _) (congrArg Prod.snd same.symm))
#print axioms separate
#print axioms project
end ConditionalPowers.OriginalDustPlanar
