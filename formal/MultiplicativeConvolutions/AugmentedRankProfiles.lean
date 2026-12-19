import MultiplicativeConvolutions.LocalRankProfiles
import MultiplicativeConvolutions.CompactProjectionParameters
/-! Add one marked target column to a differential. Its membership in the image is exactly equality of the ordinary and augmented ranks, so all membership tests can be frozen on a single neighbourhood. -/
noncomputable section
namespace MultiplicativeConvolutions.AugmentedRankProfiles
open Set Filter Topology Module
open MultiplicativeConvolutions.LocalRankProfiles
variable {U W X I : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace X] [Fintype I]
def rk (T : U→L[ℝ]W):=finrank ℝ T.toLinearMap.range
def augment (T : U→L[ℝ]W) (a : W) : U×ℝ→L[ℝ]W:=
  T.comp (ContinuousLinearMap.fst ℝ U ℝ)+(ContinuousLinearMap.toSpanSingleton ℝ a).comp (ContinuousLinearMap.snd ℝ U ℝ)
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem augment_apply (T : U→L[ℝ]W) (a : W) (z : U×ℝ) : augment T a z=T z.1+z.2 • a:=rfl
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem range_le (T : U→L[ℝ]W) (a : W) : T.toLinearMap.range≤(augment T a).toLinearMap.range:=by
  rintro _ ⟨v,rfl⟩;refine ⟨(v,0),?_⟩;change T v+(0:ℝ) • a=_;simp
omit [FiniteDimensional ℝ U] in
theorem mem_iff (T : U→L[ℝ]W) (a : W) : a∈T.toLinearMap.range ↔ rk (augment T a)=rk T:=by
  constructor
  · intro ha
    have he : (augment T a).toLinearMap.range=T.toLinearMap.range:=by
      apply le_antisymm _ (range_le T a)
      rintro _ ⟨v,rfl⟩
      exact T.toLinearMap.range.add_mem (T.toLinearMap.mem_range_self v.1) (T.toLinearMap.range.smul_mem v.2 ha)
    exact congrArg (fun S : Submodule ℝ W=>finrank ℝ S) he
  · intro hr
    have he:=Submodule.eq_of_le_of_finrank_le (range_le T a) hr.le
    rw [he]
    refine ⟨(0,1),?_⟩;change T 0+(1:ℝ) • a=_;simp
omit [FiniteDimensional ℝ W] in
theorem rank_near {T : X→U→L[ℝ]W} {x : X} (h : ContinuousAt T x) : ∀ᶠ y in 𝓝 x,rk (T x)≤rk (T y):=by
  let n:=rk (T x)
  have ho:=isOpen_setOf_nat_le_rank (𝕜:=ℝ) (E:=U) (F:=W) n
  have he (A : U→L[ℝ]W) : (n:Cardinal)≤Module.rank ℝ A.toLinearMap.range ↔ n≤rk A:=by rw [←Module.finrank_eq_rank];exact Nat.cast_le
  have hh : ∀ᶠ y in 𝓝 x, (n:Cardinal)≤Module.rank ℝ (T y).toLinearMap.range:=h (ho.mem_nhds ((he _).mpr le_rfl))
  exact hh.mono (fun y hy=>(he _).mp hy)
set_option maxHeartbeats 450000 in
theorem freeze (Ω : Set X) (ho : IsOpen Ω) (hne : Ω.Nonempty) (A : I→W) (T : X→U→L[ℝ]W) (hT : ContinuousOn T Ω) :
    ∃ x∈Ω,∀ᶠ y in 𝓝 x,y∈Ω ∧ rk (T y)=rk (T x) ∧ ∀ i,A i∈(T x).toLinearMap.range→A i∈(T y).toLinearMap.range:=by
  let r : Option I→X→ℕ
    | none=>fun x=>rk (T x)
    | some i=>fun x=>rk (augment (T x) (A i))
  have hb (x : X) (_ : x∈Ω) (i) : r i x≤finrank ℝ W:=by cases i with
    | none=>exact (T x).toLinearMap.range.finrank_le
    | some i=>exact (augment (T x) (A i)).toLinearMap.range.finrank_le
  have hl (x : X) (hx : x∈Ω) (i) : ∀ᶠ y in 𝓝 x,r i x≤r i y:=by
    have hc:=(hT x hx).continuousAt (ho.mem_nhds hx)
    cases i with
    | none=>exact rank_near (T:=T) (x:=x) hc
    | some i=>
      have hcomp : ContinuousAt (fun z=> (T z).comp (ContinuousLinearMap.fst ℝ U ℝ)) x:=hc.clm_comp continuousAt_const
      let C : U×ℝ→L[ℝ]W := (ContinuousLinearMap.toSpanSingleton ℝ (A i)).comp (ContinuousLinearMap.snd ℝ U ℝ)
      have hcst : ContinuousAt (fun _ : X=>C) x:=continuousAt_const
      have haug := hcomp.add hcst
      exact rank_near (T:=fun y=>augment (T y) (A i)) (x:=x) haug
  obtain ⟨x,hx,hz⟩:=locally_constant Ω ho hne r _ hb hl
  refine ⟨x,hx,hz.mono (fun y hy=>⟨hy.1,hy.2 none,fun i hi=>(mem_iff _ _).mpr ?_⟩)⟩
  exact (hy.2 (some i)).trans (((mem_iff _ _).mp hi).trans (hy.2 none).symm)
end MultiplicativeConvolutions.AugmentedRankProfiles
