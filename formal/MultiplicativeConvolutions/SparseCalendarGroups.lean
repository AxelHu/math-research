import MultiplicativeConvolutions.EmptyGroupConcentration
import Mathlib.Analysis.SpecificLimits.Basic

/-! Grouping independent block letters supplies exponentially few bad
calendars. Representatives exist at bounded gaps even when a group is
empty, since an empty group can use its first position merely as a
rounding placeholder. -/
noncomputable section
namespace MultiplicativeConvolutions.SparseCalendarGroups
open Set Filter Topology MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.EmptyGroupConcentration

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def offset (active : ℕ→Prop) (m g : ℕ) : ℕ :=
  if h : ∃ k, k<m ∧ active (g*m+k) then h.choose else 0

def representative (active : ℕ→Prop) (m g : ℕ) : ℕ := g*m+offset active m g

theorem offset_lt (active : ℕ→Prop) {m : ℕ} (hm : 0<m) (g : ℕ) :
    offset active m g<m := by
  classical
  by_cases h : ∃ k, k<m ∧ active (g*m+k)
  · rw [offset,dif_pos h]
    exact h.choose_spec.1
  · rw [offset,dif_neg h]
    exact hm

theorem representative_active (active : ℕ→Prop) (m g : ℕ)
    (h : ∃ k, k<m ∧ active (g*m+k)) :
    active (representative active m g) := by
  classical
  rw [representative,offset,dif_pos h]
  exact h.choose_spec.2

theorem representative_gaps (active : ℕ→Prop) {m : ℕ} (hm : 0<m) (g : ℕ) :
    representative active m g<representative active m (g+1) ∧
      representative active m (g+1)≤representative active m g+2*m := by
  have H := offset_lt active hm g
  have H' := offset_lt active hm (g+1)
  have E : (g+1)*m=g*m+m := Nat.succ_mul _ _
  unfold representative
  rw [E]
  omega

variable {A : Type*} [MeasurableSpace A]

def emptyGroup (inactive : Set A) (m : ℕ) : Set (Fin m→A) :=
  Set.univ.pi (fun _=>inactive)

theorem empty_group_probability (μ : Measure A) [IsProbabilityMeasure μ]
    (inactive : Set A) (m : ℕ) :
    (Measure.pi (fun _ : Fin m=>μ)) (emptyGroup inactive m)=(μ inactive)^m := by
  rw [emptyGroup,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem empty_group_probability_real (μ : Measure A) [IsProbabilityMeasure μ]
    (inactive : Set A) (m : ℕ) :
    (Measure.pi (fun _ : Fin m=>μ)).real (emptyGroup inactive m)=(μ.real inactive)^m := by
  rw [measureReal_def,measureReal_def,empty_group_probability,ENNReal.toReal_pow]

theorem small_group_empty_probability (μ : Measure A) [IsProbabilityMeasure μ]
    (inactive : Set A) (hi : μ.real inactive<1) {κ : ℝ} (hκ : 0<κ) :
    ∃ m : ℕ,0<m ∧ (μ.real inactive)^m*(Real.exp 1-1)≤κ/2 := by
  have hT := (tendsto_pow_atTop_nhds_zero_of_lt_one (measureReal_nonneg (μ:=μ)) hi).mul_const (Real.exp 1-1)
  rw [zero_mul] at hT
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hT.eventually_lt_const (half_pos hκ))
  exact ⟨n+1,Nat.succ_pos _,(hn (n+1) n.le_succ).le⟩

def emptyMarker (inactive : Set A) (m : ℕ) (x : Fin m→A) : Fin 2 :=
  if x∈emptyGroup inactive m then 0 else 1

theorem emptyMarker_measurable (inactive : Set A) (hi : MeasurableSet inactive) (m : ℕ) :
    Measurable (emptyMarker inactive m) := by
  classical
  have H : Measurable (Set.piecewise (emptyGroup inactive m)
      (fun _ : Fin m→A=>(0:Fin 2)) (fun _=>(1:Fin 2))) :=
    measurable_const.piecewise (MeasurableSet.univ_pi (fun _=>hi)) measurable_const
  simpa only [Set.piecewise,emptyMarker] using H

theorem emptyMarker_zero_mass (μ : Measure A) [IsProbabilityMeasure μ]
    (inactive : Set A) (hi : MeasurableSet inactive) (m : ℕ) :
    ((Measure.pi (fun _ : Fin m=>μ)).map (emptyMarker inactive m)).real {0}=(μ.real inactive)^m := by
  have H : emptyMarker inactive m ⁻¹' ({0}:Set (Fin 2))=emptyGroup inactive m := by
    ext x
    by_cases hx : x∈emptyGroup inactive m <;> simp [emptyMarker,hx]
  rw [measureReal_def,Measure.map_apply (emptyMarker_measurable inactive hi m) (measurableSet_singleton _),H]
  exact empty_group_probability_real μ inactive m

variable {I : Type*} [Fintype I]

theorem independent_empty_groups_exponential
    (μ : Measure A) [IsProbabilityMeasure μ] (inactive : Set A) (hi : MeasurableSet inactive)
    (m : ℕ) {κ : ℝ} (hκ : (μ.real inactive)^m*(Real.exp 1-1)≤κ/2) :
    (Measure.pi (fun _ : I=>Measure.pi (fun _ : Fin m=>μ))).real
      {x | κ*(Fintype.card I:ℝ)≤markerCount (fun i=>emptyMarker inactive m (x i))}≤
      Real.exp (-(κ*(Fintype.card I:ℝ))/2) := by
  let ν := (Measure.pi (fun _ : Fin m=>μ)).map (emptyMarker inactive m)
  let H (x : I→Fin m→A) (i : I) := emptyMarker inactive m (x i)
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (emptyMarker_measurable inactive hi m).aemeasurable
  have hm : Measurable H := measurable_pi_lambda _ fun i=>
    (emptyMarker_measurable inactive hi m).comp (measurable_pi_apply i)
  have hMap : (Measure.pi (fun _ : I=>Measure.pi (fun _ : Fin m=>μ))).map H=Measure.pi (fun _ : I=>ν) :=
    Measure.pi_map_pi (fun _=>(emptyMarker_measurable inactive hi m).aemeasurable)
  have hSet : MeasurableSet {x : I→Fin 2 | κ*(Fintype.card I:ℝ)≤markerCount x} :=
    (measurable_of_countable (markerCount (I:=I))) measurableSet_Ici
  have J := empty_group_exponential_bound (fun _ : I=>ν)
    (q:=(μ.real inactive)^m) (fun _=> (emptyMarker_zero_mass μ inactive hi m).le) hκ
  rw [←hMap,measureReal_def,Measure.map_apply hm hSet] at J
  exact J

end MultiplicativeConvolutions.SparseCalendarGroups
