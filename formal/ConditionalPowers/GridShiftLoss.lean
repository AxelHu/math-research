import ConditionalPowers.ShiftedEntropy
import Mathlib.Tactic

/-! Translating the grid by a vector in the unit cube creates only
two possible labels per coordinate in either direction. The bound
is for the actual coupled probabilities of the two readings. -/
noncomputable section
namespace ConditionalPowers.GridShiftLoss
open MeasureTheory Set Filter Real Finset
open EntropyLower ShiftedEntropy EntropyFromLabels MeasureLabelEntropy

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]

def stepGrid (L : ℕ) (z : Grid L) (e : ℤ) : Grid L :=
  clippedGrid L ((z.val+e:ℤ):ℝ)

theorem stepGrid_of_in_interval (L : ℕ) (z z' : Grid L) (e : ℤ)
    (h : z.val+e=z'.val) : stepGrid L z e=z' := by
  apply Subtype.ext
  change max (-(L:ℤ)) (min (L:ℤ) ⌊((z.val+e:ℤ):ℝ)⌋)=z'.val
  rw [Int.floor_intCast,h,min_eq_right z'.property.2,max_eq_right z'.property.1]

theorem grid_shift_step (L : ℕ) (a s : ℝ) (hs₀ : 0≤s) (hs₁ : s≤1) :
    (clippedGrid L (a+s)=clippedGrid L a ∨
      clippedGrid L (a+s)=stepGrid L (clippedGrid L a) 1) ∧
    (clippedGrid L a=clippedGrid L (a+s) ∨
      clippedGrid L a=stepGrid L (clippedGrid L (a+s)) (-1)) := by
  have h₁ : ⌊a⌋≤⌊a+s⌋ := Int.floor_le_floor (le_add_of_nonneg_right hs₀)
  have h₂ : ⌊a+s⌋≤⌊a⌋+1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by linarith)
  have hM : (clippedGrid L a).val ≤ (clippedGrid L (a+s)).val ∧
      (clippedGrid L (a+s)).val ≤ (clippedGrid L a).val+1 := by
    change _ ≤ _ ∧ _
    simp only [clippedGrid]
    omega
  have hh : (clippedGrid L a).val = (clippedGrid L (a+s)).val ∨
      (clippedGrid L a).val+1=(clippedGrid L (a+s)).val := by omega
  rcases hh with ee|ee
  · have he : clippedGrid L a=clippedGrid L (a+s) := Subtype.ext ee
    exact ⟨Or.inl he.symm,Or.inl he⟩
  · exact ⟨Or.inr (stepGrid_of_in_interval L _ _ 1 ee).symm,
      Or.inr (stepGrid_of_in_interval L _ _ (-1) (by omega)).symm⟩

def neighbors (L : ℕ) (z : J→Grid L) (e : ℤ) : Finset (J→Grid L) :=
  by classical exact Fintype.piFinset fun j=>{z j,stepGrid L (z j) e}

theorem neighbors_card (L : ℕ) (z : J→Grid L) (e : ℤ) :
    (neighbors L z e).card≤2^Fintype.card J := by
  classical
  unfold neighbors
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _j : J,2 := Finset.prod_le_prod' fun j _=>((Finset.card_insert_le _ _).trans_eq (by simp))
    _ = _ := by simp

theorem entropy_shift_loss (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X→J→ℝ) (hf : Measurable F) (L : ℕ) (s : J→ℝ) (hs : ∀ j,0≤s j ∧ s j≤1) :
    let H (t : J→ℝ) := ∑ i,sh (labelProbability μ (fun x=>shiftedGrid L F (t,x)) i)
    |H s-H 0|≤(Fintype.card J:ℝ)*log 2 := by
  classical
  let u (x : X) := shiftedGrid L F (0,x)
  let v (x : X) := shiftedGrid L F (s,x)
  have hu : Measurable u := (shiftedGrid_measurable L F hf).comp (measurable_const.prodMk measurable_id)
  have hv : Measurable v := (shiftedGrid_measurable L F hf).comp (measurable_const.prodMk measurable_id)
  have hUV : ∀ᵐ x ∂μ,v x∈neighbors L (u x) 1 := by
    refine ae_of_all _ fun x=>?_
    apply Fintype.mem_piFinset.mpr
    intro j
    have H := (grid_shift_step L (F x j) (s j) (hs j).1 (hs j).2).1
    simpa only [u,v,shiftedGrid,Pi.zero_apply,add_zero,Finset.mem_insert,Finset.mem_singleton] using H
  have hVU : ∀ᵐ x ∂μ,u x∈neighbors L (v x) (-1) := by
    refine ae_of_all _ fun x=>?_
    apply Fintype.mem_piFinset.mpr
    intro j
    have H := (grid_shift_step L (F x j) (s j) (hs j).1 (hs j).2).2
    simpa only [u,v,shiftedGrid,Pi.zero_apply,add_zero,Finset.mem_insert,Finset.mem_singleton] using H
  let N := (2:ℝ)^Fintype.card J
  have hN : 0<N := by dsimp only [N]; positivity
  have hCUV (z : J→Grid L) : ((neighbors L z 1).card:ℝ)≤N := by
    dsimp only [N]
    exact_mod_cast neighbors_card L z 1
  have hCVU (z : J→Grid L) : ((neighbors L z (-1)).card:ℝ)≤N := by
    dsimp only [N]
    exact_mod_cast neighbors_card L z (-1)
  have h₁ := actual_observation_entropy μ u v hu hv (neighbors L · 1) hN hCUV hUV
  have h₂ := actual_observation_entropy μ v u hv hu (neighbors L · (-1)) hN hCVU hVU
  have hLog : log N=(Fintype.card J:ℝ)*log 2 := by
    unfold N
    rw [Real.log_pow]
  rw [hLog] at h₁ h₂
  dsimp only
  change |(∑ i,sh (labelProbability μ v i))-(∑ i,sh (labelProbability μ u i))|≤_
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem shifted_entropy_average_loss
    (μ : Measure X) [IsProbabilityMeasure μ] (σ : Measure (J→ℝ)) [IsProbabilityMeasure σ]
    (F : X→J→ℝ) (hf : Measurable F) (L : ℕ)
    (hσ : ∀ᵐ s ∂σ,∀ j,0≤s j ∧ s j≤1) :
    let H (s : J→ℝ) := ∑ i,sh (labelProbability μ (fun x=>shiftedGrid L F (s,x)) i)
    |(∫ s,H s ∂σ)-H 0|≤(Fintype.card J:ℝ)*log 2 := by
  classical
  let B : ℝ := (Fintype.card J:ℝ)*log 2
  let H (s : J→ℝ) := ∑ i,sh (labelProbability μ (fun x=>shiftedGrid L F (s,x)) i)
  change |(∫ s,H s ∂σ)-H 0|≤B
  have hHM : Measurable H := Finset.measurable_sum _ (fun i _=>
    continuous_negMulLog.measurable.comp
      (measured_shifted_probability μ (shiftedGrid L F) (shiftedGrid_measurable L F hf) i))
  have hAbs : ∀ᵐ s ∂σ,|H s-H 0|≤B :=
    hσ.mono fun s hs=>entropy_shift_loss μ F hf L s hs
  have hInt : Integrable H σ := by
    apply Integrable.of_bound hHM.aestronglyMeasurable (B+|H 0|)
    filter_upwards [hAbs] with s hs
    rw [Real.norm_eq_abs]
    calc
      |H s| = |(H s-H 0)+H 0| := by congr 1; ring
      _ ≤ |H s-H 0|+|H 0| := abs_add_le _ _
      _ ≤ _ := add_le_add hs le_rfl
  have hUp : (∫ s,H s ∂σ)≤H 0+B := by
    have HH := integral_mono_ae hInt (integrable_const (H 0+B))
      (hAbs.mono fun s hs=>show H s≤H 0+B from by linarith [(abs_le.mp hs).2])
    simpa only [integral_const,probReal_univ,one_smul] using HH
  have hLow : H 0-B≤(∫ s,H s ∂σ) := by
    have HH := integral_mono_ae (integrable_const (H 0-B)) hInt
      (hAbs.mono fun s hs=>show H 0-B≤H s from by linarith [(abs_le.mp hs).1])
    simpa only [integral_const,probReal_univ,one_smul] using HH
  exact abs_le.mpr ⟨by linarith only [hLow],by linarith only [hUp]⟩

/-- The actual continuous minorant used to choose a fixed entropy
window. A translated grid averaged over a unit-cube shift changes
the unshifted entropy by at most k log 2, uniformly in the observation. -/
theorem continuous_grid_minorant {P : Type*} [TopologicalSpace P] [FrechetUrysohnSpace P]
    (μ : Measure X) [IsProbabilityMeasure μ] (σ : Measure (J→ℝ)) [IsProbabilityMeasure σ]
    (hσ : ∀ j t,σ {s : J→ℝ | s j=t}=0)
    (hBox : ∀ᵐ s ∂σ,∀ j,0≤s j ∧ s j≤1)
    (F : P→X→J→ℝ) (hf : ∀ v,Measurable (F v)) (hc : ∀ x j,Continuous (fun v=>F v x j))
    (L : ℕ) :
    let B : ℝ := (Fintype.card J:ℝ)*log 2
    let H (v : P) (s : J→ℝ) := ∑ i,sh (labelProbability μ (fun x=>shiftedGrid L (F v) (s,x)) i)
    ∃ Q : P→ℝ, Continuous Q ∧ ∀ v, H v 0-2*B≤Q v ∧ Q v≤H v 0 := by
  classical
  dsimp only
  let B : ℝ := (Fintype.card J:ℝ)*log 2
  let H (v : P) (s : J→ℝ) := ∑ i,sh (labelProbability μ (fun x=>shiftedGrid L (F v) (s,x)) i)
  let A (v : P) := ∫ s,H v s ∂σ
  let Q (v : P) := A v-B
  have hA : Continuous A :=
    shifted_grid_entropy_continuous μ σ hσ L F hf hc
  refine ⟨Q,hA.sub continuous_const,?_⟩
  intro v
  have hu : |A v-H v 0|≤B := shifted_entropy_average_loss μ σ _ (hf v) L hBox
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  change H v 0-2*B≤A v-B ∧ A v-B≤H v 0
  exact ⟨by linarith only [hl],by linarith only [hh]⟩

#print axioms grid_shift_step
#print axioms entropy_shift_loss
#print axioms shifted_entropy_average_loss
#print axioms continuous_grid_minorant
end ConditionalPowers.GridShiftLoss
