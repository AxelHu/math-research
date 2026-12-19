import MultiplicativeConvolutions.BareAffineSystem
import MultiplicativeConvolutions.OriginalHighPlaneSublevel
import MultiplicativeConvolutions.OriginalSourceSupport
import MultiplicativeConvolutions.SourceClockBounds
/-! The uniform analytic sublevel lemma in its original arbitrary finite-dimensional normed-family form, on the actual heterogeneous signed input alphabets. The zero parameter is excluded by the unit norm, not by a jet certificate. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalUniformSublevel
open Set MeasureTheory Metric Module
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.PadOriginalAlphabets
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel MultiplicativeConvolutions.RelabelOriginalCoding
open MultiplicativeConvolutions.FiniteAnalyticFamilySublevel MultiplicativeConvolutions.OriginalSourceSupport
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {m : I→ℕ} [∀ i,NeZero (m i)]
theorem coefficients (b s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (g : J→(I→ℝ)→ℝ) (hg : ∀ j,AnalyticOnNhd ℝ (g j) Ω) {P : Set (J→ℝ)}
    (hP : IsCompact P) (hnz : ∀ c∈P,∃ x∈Ω,linearFamily g c x≠0) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ c∈P,∀ u,0<u→u<1→
      (Measure.pi (laws b s hs μ)).real {x∈K | |linearFamily g c x|≤u}≤C*u^α:=by
  let E (i):=BareAffineSystem.interval (b i) (s i)
  let C (i):=invariantCode (b i) (s i) (hs i)
  let W (i):=relabel (C i) (decode m i)
  let ρ (i):=paddedLaw m μ i
  letI : ∀ i,IsProbabilityMeasure (ρ i):=fun i=>inferInstanceAs (IsProbabilityMeasure (paddedLaw m μ i))
  have he (i) : rawLaw (W i) (ρ i)=laws b s hs μ i:=(source_laws m E C μ i).1
  have hcen (i) : (centeredLaw (W i) (ρ i)).support.Infinite:=by
    rw [show centeredLaw (W i) (ρ i)=centeredLaw (C i) (μ i) from (source_laws m E C μ i).2]
    exact centered_infinite_of_original (C i) (μ i) (b i) (s i) (map_formula _ _ _) (hp i) (hs i) (hn i)
  obtain ⟨a,B,ha,hB,hA,hB'⟩:=SourceClockBounds.bounds s hs
  have H:=finite_analytic_family_sublevel E W ρ hcen
    (fun i j=>b i (decode m i j)) (fun i j=>s i (decode m i j)) (fun i j=>map_formula _ _ (hs i) (decode m i j))
    (fun i j=>(hs i (decode m i j)).1) ha (fun i j=>hA i (decode m i j)) hB (fun i j=>hB' i (decode m i j)) hΩ hc hK hKΩ g hg hP hnz
  simpa only [he] using H
theorem unit_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (T : V→ₗ[ℝ]((I→ℝ)→ℝ)) (hT : ∀ v,AnalyticOnNhd ℝ (T v) Ω)
    (hinj : ∀ v,v≠0→∃ x∈Ω,T v x≠0) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ v,‖v‖=1→∀ u,0<u→u<1→
      (Measure.pi (laws b s hs μ)).real {x∈K | |T v x|≤u}≤C*u^α:=by
  let e:=finBasis ℝ V
  let F:=e.equivFun.toContinuousLinearEquiv
  let g (j):=T (e j)
  let P:=F '' sphere (0:V) 1
  have hm (v : V) (x : I→ℝ) : linearFamily g (F v) x=T v x:=by
    have hw:=congrArg (fun y : V=>T y x) (e.sum_repr v)
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply] using hw
  have hP : IsCompact P:=(isCompact_sphere (0:V) 1).image F.continuous
  have hnz (c) (hc : c∈P) : ∃ x∈Ω,linearFamily g c x≠0:=by
    obtain ⟨v,hv,rfl⟩:=hc
    have hv' : v≠0:=by intro he;subst v;simp at hv
    obtain ⟨x,hx,hz⟩:=hinj v hv'
    exact ⟨x,hx,by rwa [hm]⟩
  obtain ⟨α,M,hα,hM,H⟩:=coefficients b s hs μ hp hn hΩ hc hK hKΩ g (fun j=>hT _) hP hnz
  refine ⟨α,M,hα,hM,fun v hv u hu hu'=>?_⟩
  have hv' : F v∈P:=⟨v,by simpa using hv,rfl⟩
  simpa only [hm] using H (F v) hv' u hu hu'
end MultiplicativeConvolutions.OriginalUniformSublevel
