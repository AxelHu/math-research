import MultiplicativeConvolutions.ActualStoppedProductIdentity
import MultiplicativeConvolutions.UniformStoppedCalendarSmallMass

/-! The geometric stopped-calendar estimate applied to the genuine
product code. A uniform positive tail-cylinder witness at small
scales implies a power-law bound for the actual coded sublevel sets. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformCodedSublevel
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualStoppedProductIdentity
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ProductCutRefinement
open MultiplicativeConvolutions.StoppedCalendarPowerBound
open MultiplicativeConvolutions.UniformStoppedCalendarSmallMass
open MultiplicativeConvolutions.GeometricSublevelIteration
open scoped ENNReal

variable {I : Type*} [Fintype I] {m : ℕ} [NeZero m]

theorem uniform_coded_power_bound_from_uniform_witness {Z : Type*}
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {M : ℕ} (hM : 0<M) (F : Z→(I→ℝ)→ℝ)
    (L : ℕ) {ε k : ℝ} (hε : 0<ε) (hk : 0<k) {p : ℝ≥0∞} (hp : 0<p)
    (hUniform : ∀ w₀ : Z, ∀ q : ℝ,0<q → q<ε → ∀ z∈Set.univ.pi E,∀ (v : I→ℝ),
      (∀ i,Real.exp (-B)≤|v i| ∧ |v i|≤1) →
      ∃ G : Finset (I→Fin L→Fin m),
        p≤(Measure.pi (fun i=>law (μ i))) (⋃ j∈G,jointCell j) ∧
        ∀ w∈G,∀ y∈jointCell w,k*q^M < |F w₀ (z+fun i=>q*v i*jointCode E S y i)|) :
    ∃ α C c : ℝ,0<α ∧ 0<C ∧ 0<c ∧
      ∀ z u,0<u → u<c → (Measure.pi (fun i=>law (μ i))).real {x | |F z (rawCode E S x)|≤u}≤C*u^α := by
  let t := max 0 (1-Real.log ε)
  have ht : 0≤t := le_max_left _ _
  have htε : Real.exp (-t)<ε := by
    rw [←Real.exp_log hε,Real.exp_lt_exp]
    have H := le_max_right (0:ℝ) (1-Real.log ε)
    change 1-Real.log ε≤t at H
    linarith
  let D := B+(L:ℝ)*B+1
  have hD : 0<D := by dsimp [D]; positivity
  have hGap : B+(L:ℝ)*B≤D := by dsimp [D]; linarith
  have hK (n : ℕ) : ∃ K : ℕ,timeAt t D n≤(K:ℝ)*a := by
    obtain ⟨K,hK'⟩ := exists_nat_gt (timeAt t D n/a)
    exact ⟨K,((div_lt_iff₀ ha).mp hK').le⟩
  choose K hK using hK
  let P := Measure.pi (fun i=>law (μ i))
  let Q := Real.exp (-(M:ℝ)*D)
  let c := k*Real.exp (-(M:ℝ)*t)
  let p₀ := min p (ENNReal.ofReal (1/2))
  let d := 1-p₀.toReal
  have hQ0 : 0<Q := Real.exp_pos _
  have hQ1 : Q<1 := Real.exp_lt_one_iff.mpr (by
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hM)) hD)
  have hc : 0<c := by dsimp [c]; positivity
  have hp₀ : 0<p₀ := lt_min hp (by positivity)
  have hpFin : p₀≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hpHalf : p₀.toReal≤1/2 := by
    have H := (ENNReal.toReal_le_toReal hpFin ENNReal.ofReal_ne_top).mpr
      (show p₀≤ENNReal.ofReal (1/2) from min_le_right _ _)
    simpa only [ENNReal.toReal_ofReal (by norm_num : 0≤(1/2:ℝ))] using H
  have hd0 : 0<d := by dsimp [d]; linarith only [hpHalf]
  have hd1 : d<1 := sub_lt_self _ (ENNReal.toReal_pos hp₀.ne' hpFin)
  have hScale (z₀ : Z) (n : ℕ) (u : ℝ) (hu : 0<u) (huN : u<c*Q^n) :
      P.real {x | |F z₀ (rawCode E S x)|≤u}≤d^n := by
    revert n u
    apply stopped_calendar_bound_at_scale μ (fun i=>clockDuration (s i)) ha hA hB0 hB
      ht hD L hGap (fun n _=>K n) (fun n _=>hK n) hM (fun x=>F z₀ (rawCode E S x)) hk
    intro n w hw
    let T := timeAt t D n
    have hT : t≤T := by
      dsimp [T,timeAt]
      have H : 0≤(n:ℝ)*D := by positivity
      linarith
    obtain ⟨z,v,hz,hv,hIdent⟩ := actual_product_cell_identity E S b s h hs ha hA hB0 hB
      (ht.trans hT) hw
    have hTε : Real.exp (-T)<ε := (Real.exp_le_exp.mpr (neg_le_neg hT)).trans_lt htε
    obtain ⟨G,hG,hMass⟩  := hUniform z₀ (Real.exp (-T)) (Real.exp_pos _) hTε z hz v hv
    refine ⟨G,hG,fun x hx hTail=>?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hTail
    obtain ⟨hjG,hxG⟩ := mem_iUnion.mp hj
    have H := (hMass j hjG (jointKeyTail w x) hxG).le
    rw [←hIdent x hx] at H
    have Eq : Real.exp (-(M:ℝ)*T)=Real.exp (-T)^M := by
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    rw [show timeAt t D n=T from rfl,Eq]
    exact H
  let vals (u : ℝ) : Set ℝ := insert 0 (Set.range (fun z=>P.real {x | |F z (rawCode E S x)|≤u}))
  have hBound (u : ℝ) : BddAbove (vals u) := by
    refine ⟨1,?_⟩
    rintro v (hv|⟨z,rfl⟩)
    · rw [Set.mem_singleton_iff.mp hv]; norm_num
    · rw [←probReal_univ (μ:=P)]
      exact measureReal_mono (Set.subset_univ _)
  have hSup : ∀ n u,0<u → u<c*Q^n → sSup (vals u)≤d^n := by
    intro n u hu hun
    apply csSup_le (show (vals u).Nonempty from ⟨0,Set.mem_insert _ _⟩)
    rintro v (hv|⟨z,rfl⟩)
    · rw [Set.mem_singleton_iff.mp hv]; positivity
    · exact hScale z n u hu hun
  obtain ⟨α,C,hα,hC,H⟩ := power_bound_from_geometric_scales
    (F:=fun u=>sSup (vals u)) (M:=fun n=>d^n) hQ0 hQ1 hd0 hd1 hc zero_lt_one
    (by change d^0≤1; rw [pow_zero]) (fun n=>by change d^(n+1)≤d*d^n; rw [pow_succ,mul_comm]) hSup
  exact ⟨α,C,c,hα,hC,hc,fun z u hu huc=>
    (le_csSup (hBound u) (Set.mem_insert_of_mem _ ⟨z,rfl⟩)).trans (H u hu huc)⟩

end MultiplicativeConvolutions.UniformCodedSublevel
