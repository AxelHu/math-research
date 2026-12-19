import MultiplicativeConvolutions.ActualStoppedProductIdentity
import MultiplicativeConvolutions.StoppedCalendarPowerBound

/-! The geometric stopped-calendar estimate applied to the genuine
product code. A uniform positive tail-cylinder witness at small
scales implies a power-law bound for the actual coded sublevel sets. -/
noncomputable section
namespace MultiplicativeConvolutions.CodedSublevelPowerLaw
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualStoppedProductIdentity
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ProductCutRefinement
open MultiplicativeConvolutions.StoppedCalendarPowerBound
open scoped ENNReal

variable {I : Type*} [Fintype I] {m : ℕ} [NeZero m]

theorem coded_power_bound_from_uniform_witness
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {M : ℕ} (hM : 0<M) (F : (I→ℝ)→ℝ)
    (L : ℕ) {ε k : ℝ} (hε : 0<ε) (hk : 0<k) {p : ℝ≥0∞} (hp : 0<p)
    (hUniform : ∀ q : ℝ,0<q → q<ε → ∀ z∈Set.univ.pi E,∀ (v : I→ℝ),
      (∀ i,Real.exp (-B)≤|v i| ∧ |v i|≤1) →
      ∃ G : Finset (I→Fin L→Fin m),
        p≤(Measure.pi (fun i=>law (μ i))) (⋃ j∈G,jointCell j) ∧
        ∀ w∈G,∀ y∈jointCell w,k*q^M < |F (z+fun i=>q*v i*jointCode E S y i)|) :
    ∃ α C c : ℝ,0<α ∧ 0<C ∧ 0<c ∧
      ∀ u,0<u → u<c → (Measure.pi (fun i=>law (μ i))).real {x | |F (rawCode E S x)|≤u}≤C*u^α := by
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
  apply stopped_calendar_power_law μ (fun i=>clockDuration (s i)) ha hA hB0 hB
    ht hD L hGap (fun n _=>K n) (fun n _=>hK n) hM (fun x=>F (rawCode E S x)) hk hp
  intro n w hw
  let T := timeAt t D n
  have hT : t≤T := by
    dsimp [T,timeAt]
    have H : 0≤(n:ℝ)*D := by positivity
    linarith
  obtain ⟨z,v,hz,hv,hIdent⟩ := actual_product_cell_identity E S b s h hs ha hA hB0 hB
    (ht.trans hT) hw
  have hTε : Real.exp (-T)<ε := (Real.exp_le_exp.mpr (neg_le_neg hT)).trans_lt htε
  obtain ⟨G,hG,hMass⟩ := hUniform (Real.exp (-T)) (Real.exp_pos _) hTε z hz v hv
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

end MultiplicativeConvolutions.CodedSublevelPowerLaw
