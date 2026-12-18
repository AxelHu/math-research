import ConditionalPowers.ProductClockEquilibrium
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic

/-! Positivity and finiteness of the synchronized clock survival density,
provided the candidate reference Haar law gives positive mass to an open
interior box and finite mass to the containing compact box. -/
noncomputable section
namespace ConditionalPowers.ClockDensityNormalization
open MeasureTheory Measure Set Filter Topology
open RealClockStationary ClockDensityTransport MultiplicativeConvolutions
open scoped ENNReal

variable {I X : Type*} [Fintype I] {A : I→Type*} [∀ i,Fintype (A i)]
variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

def jointDensity (p d : ∀ i,A i→ℝ) (delay : I→X→ℝ) (x : X) : ℝ≥0∞ :=
  ∏ i,survivalDensity (p i) (d i) (delay i x)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem jointDensity_measurable (p d : ∀ i,A i→ℝ) (delay : I→X→ℝ)
    (hDelay : ∀ i,Measurable (delay i)) : Measurable (jointDensity p d delay) :=
  Finset.measurable_prod _ (fun i _=>(survivalDensity_measurable (p i) (d i)).comp (hDelay i))

theorem survivalDensity_le_one {J : Type*} [Fintype J] (p d : J→ℝ)
    (hp : ∀ j,0≤p j) (hs : ∑ j,p j=1) (v : ℝ) : survivalDensity p d v≤1 := by
  unfold survivalDensity
  split
  · have H : survive p d v≤1 := calc
      _ ≤ ∑ j,p j := Finset.sum_le_sum (fun j _=>by split <;> simp [hp])
      _ = 1 := hs
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal H
  · exact zero_le_one

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem jointDensity_le_one (p d : ∀ i,A i→ℝ) (delay : I→X→ℝ)
    (hp : ∀ i j,0≤p i j) (hs : ∀ i,∑ j,p i j=1) (x : X) :
    jointDensity p d delay x≤1 := by
  unfold jointDensity
  simpa only [Finset.prod_const_one] using
    Finset.prod_le_prod' (s:=Finset.univ) (fun i _=>survivalDensity_le_one (p i) (d i) (hp i) (hs i) (delay i x))

theorem survivalDensity_eq_one {J : Type*} [Fintype J] (p d : J→ℝ)
    (hs : ∑ j,p j=1) {v : ℝ} (h₀ : 0≤v) (hV : ∀ j,v<d j) :
    survivalDensity p d v=1 := by
  rw [survivalDensity,if_pos h₀]
  unfold survive
  simp only [hV,if_true,hs,ENNReal.ofReal_one]

theorem survivalDensity_zero_outside {J : Type*} [Fintype J] (p d : J→ℝ)
    {v R : ℝ} (hD : ∀ j,d j≤R) (hV : v∉Ico 0 R) : survivalDensity p d v=0 := by
  by_cases h : 0≤v
  · have hv : R≤v := le_of_not_gt fun h' => hV ⟨h,h'⟩
    rw [survivalDensity,if_pos h]
    unfold survive
    have h' (j : J) : ¬ v<d j := not_lt_of_ge ((hD j).trans hv)
    simp only [h',if_false,Finset.sum_const_zero,ENNReal.ofReal_zero]
  · rw [survivalDensity,if_neg h]

def clockBox (delay : I→X→ℝ) (R : I→ℝ) : Set X :=
  {x | ∀ i,delay i x ∈ Icc 0 (R i)}

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem density_zero_outside_box (p d : ∀ i,A i→ℝ) (delay : I→X→ℝ)
    (R : I→ℝ) (hD : ∀ i j,d i j≤R i) {x : X} (hx : x∉clockBox delay R) :
    jointDensity p d delay x=0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,delay i x∉Icc 0 (R i) := not_forall.mp hx
  have h₀ := survivalDensity_zero_outside (p i) (d i) (hD i)
    (fun e : delay i x∈Ico 0 (R i)=>hi ⟨e.1,e.2.le⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ i) h₀

theorem jointDensity_measure_finite_positive
    (m : Measure X) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (p d : ∀ i,A i→ℝ) (delay : I→X→ℝ) (hDelay : ∀ i,Continuous (delay i))
    (hp : ∀ i j,0≤p i j) (hs : ∀ i,∑ j,p i j=1)
    (R : I→ℝ) (hD : ∀ i j,d i j≤R i) (hCompact : IsCompact (clockBox delay R))
    (U : Set X) (hOpen : IsOpen U) (hNe : U.Nonempty)
    (hInterior : ∀ x∈U,∀ i,0≤delay i x ∧ ∀ j,delay i x<d i j) :
    let m' := m.withDensity (jointDensity p d delay)
    0<m' univ ∧ m' univ<∞ := by
  intro m'
  have hUpper (x : X) : jointDensity p d delay x≤(clockBox delay R).indicator (fun _=>1) x := by
    by_cases hx : x∈clockBox delay R
    · rw [indicator_of_mem hx]
      exact jointDensity_le_one p d delay hp hs x
    · rw [indicator_of_notMem hx,density_zero_outside_box p d delay R hD hx]
  have hLower (x : X) : U.indicator (fun _=>1) x≤jointDensity p d delay x := by
    by_cases hx : x∈U
    · rw [indicator_of_mem hx]
      apply le_of_eq
      symm
      unfold jointDensity
      simp only [fun i=>survivalDensity_eq_one (p i) (d i) (hs i) (hInterior x hx i).1 (hInterior x hx i).2]
      simp
    · rw [indicator_of_notMem hx]
      exact zero_le _
  have hBoxMeas : MeasurableSet (clockBox delay R) := by
    have e : clockBox delay R = ⋂ i,(delay i)⁻¹' Icc 0 (R i) := by
      ext x
      simp only [clockBox,mem_setOf_eq,mem_iInter,mem_preimage]
    rw [e]
    exact MeasurableSet.iInter (fun i=>measurableSet_Icc.preimage (hDelay i).measurable)
  change 0<(m.withDensity (jointDensity p d delay)) univ ∧
    (m.withDensity (jointDensity p d delay)) univ<∞
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have H₁ := lintegral_mono (μ:=m) hLower
  have H₂ := lintegral_mono (μ:=m) hUpper
  rw [lintegral_indicator hOpen.measurableSet,lintegral_const,Measure.restrict_apply_univ,one_mul] at H₁
  rw [lintegral_indicator hBoxMeas,lintegral_const,Measure.restrict_apply_univ,one_mul] at H₂
  exact ⟨(hOpen.measure_pos m hNe).trans_le H₁,H₂.trans_lt hCompact.measure_lt_top⟩

#print axioms jointDensity_measure_finite_positive
end ConditionalPowers.ClockDensityNormalization
