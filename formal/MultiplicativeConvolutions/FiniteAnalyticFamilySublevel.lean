import MultiplicativeConvolutions.CompactUniformAnalyticSublevel

/-! Analytic finite linear combinations have continuous parameter jets.
The compact coefficient family formulation includes every unit sphere
of a fixed finite-dimensional normed space after choosing a basis. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteAnalyticFamilySublevel
open Set Metric Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.CompactUniformAnalyticSublevel

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def linearFamily (g : J→(I→ℝ)→ℝ) (c : J→ℝ) (x : I→ℝ) : ℝ :=
  ∑ j,c j • g j x

omit [DecidableEq I] in
theorem linearFamily_analytic {Ω : Set (I→ℝ)} (g : J→(I→ℝ)→ℝ)
    (hg : ∀ j,AnalyticOnNhd ℝ (g j) Ω) (c : J→ℝ) :
    AnalyticOnNhd ℝ (linearFamily g c) Ω := by
  exact Finset.univ.analyticOnNhd_fun_sum fun j _=>(hg j).const_smul (c:=c j)

omit [DecidableEq I] in
theorem iteratedFDeriv_linearFamily {Ω : Set (I→ℝ)} (g : J→(I→ℝ)→ℝ)
    (hg : ∀ j,AnalyticOnNhd ℝ (g j) Ω) (c : J→ℝ) {x : I→ℝ} (hx : x∈Ω) (n : ℕ) :
    iteratedFDeriv ℝ n (linearFamily g c) x=∑ j,c j • iteratedFDeriv ℝ n (g j) x := by
  unfold linearFamily
  change iteratedFDeriv ℝ n (fun y=>∑ j,(c j • g j) y) x = _
  rw [iteratedFDeriv_fun_sum_apply (fun j _=>((hg j x hx).const_smul (c:=c j)).contDiffAt)]
  exact Finset.sum_congr rfl (fun j _=>iteratedFDeriv_const_smul_apply (a:=c j) ((hg j x hx).contDiffAt))

omit [DecidableEq I] in
theorem continuousOn_linearFamily_jet {Ω : Set (I→ℝ)} (g : J→(I→ℝ)→ℝ)
    (hg : ∀ j,AnalyticOnNhd ℝ (g j) Ω) (n : ℕ) {C : Set (J→ℝ)} :
    ContinuousOn (fun p : C×(I→ℝ)=>iteratedFDeriv ℝ n (linearFamily g p.1.1) p.2)
      (Set.univ ×ˢ Ω) := by
  have H (j : J) :
      ContinuousOn (fun p : C×(I→ℝ)=>p.1.1 j • iteratedFDeriv ℝ n (g j) p.2)
        (Set.univ ×ˢ Ω) :=
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
      (((hg j).iteratedFDeriv n).continuousOn.comp continuousOn_snd (fun _ h=>h.2))
  exact (continuousOn_finset_sum _ (fun j _=>H j)).congr
    (fun p hp=>iteratedFDeriv_linearFamily g hg p.1.1 hp.2 n)

theorem finite_analytic_family_sublevel {m : ℕ} [NeZero m]
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (g : J→(I→ℝ)→ℝ) (hg : ∀ j,AnalyticOnNhd ℝ (g j) Ω)
    {P : Set (J→ℝ)} (hP : IsCompact P) (hnz : ∀ c∈P,∃ x∈Ω,linearFamily g c x≠0) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ c∈P,∀ u,0<u → u<1 →
      (Measure.pi (fun i=>rawLaw (S i) (μ i))).real {x∈K | |linearFamily g c x|≤u}≤C*u^α := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  obtain ⟨α,C,hα,hC,H⟩ := compact_uniform_analytic_sublevel E S μ hμ b s h hs ha hA hB0 hB
    hΩ hpΩ hK hKΩ (fun c : P=>linearFamily g c.1) (fun c=>linearFamily_analytic g hg c.1)
    (fun n=>continuousOn_linearFamily_jet g hg n (C:=P)) (fun c=>hnz c.1 c.2)
  exact ⟨α,C,hα,hC,fun c hc u hu hu1=>H ⟨c,hc⟩ u hu hu1⟩

end MultiplicativeConvolutions.FiniteAnalyticFamilySublevel
