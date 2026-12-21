import CutOverlaps.PastSplice

/-! Reverse absolute continuity at the original cut transfers
the fixed-past bound to the true law. The cutoff is independent
of the observation, the mesh and the side label. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Finset
variable {A K : Type*} [MeasurableSpace A] [Fintype K]
    (p : Process A) (C : Cells (Path A)) (L : Path A → K → Fin 7)

theorem splice_alarm (future : futureOnly C) (hL : Measurable L)
    {D : ℝ} (pos : 0 < D) :
    (joint p.law 0).real (caught C (alarm (complete L) p.law C D)) ≤
      Fintype.card (K → Fin 7) / D := by
  let E := caught C (alarm (complete L) p.law C D)
  have m : MeasurableSet E := caught_meas _ _ fun U =>
    complete_sub hL _ (alarm_known _ _ _ _ U)
  let F := splice 0 ⁻¹' E
  have mf : MeasurableSet F := m.preimage (measurable_splice _)
  have eq : (joint p.law 0).real E = (p.law.prod p.law).real F := by
    rw [measureReal_def,joint,Measure.map_apply (measurable_splice _) m]
    rfl
  let f := F.indicator (1:Path A × Path A → ℝ)
  have it : Integrable f (p.law.prod p.law) := (integrable_const _).indicator mf
  rw [eq,←integral_indicator_one mf]
  change (∫ z, f z ∂p.law.prod p.law) ≤ _
  rw [integral_prod f it]
  refine (integral_mono it.integral_prod_left (integrable_const _)
    (show _ ≤ (fun _ => (Fintype.card (K → Fin 7):ℝ) / D) from ?_)).trans_eq ?_
  · intro x
    let S := Prod.mk x ⁻¹' F
    have ms : MeasurableSet S := mf.preimage measurable_prodMk_left
    change (∫ y, S.indicator (1:Path A → ℝ) y ∂p.law) ≤ _
    rw [integral_indicator_one ms,le_div_iff₀ pos,mul_comm]
    exact fixed_past p C L future pos x
  rw [integral_const,probReal_univ,one_smul]

variable [Countable A]

theorem small_alarm (K : Type*) [Fintype K] {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ C : Cells (Path A), futureOnly C →
      ∀ L : Path A → K → Fin 7, Measurable L →
      p.law.real (caught C (alarm (complete L) p.law C D)) ≤ η := by
  have ac : Uniformly (fun _ : Unit => joint p.law 0) (fun _ => p.law) := by
    intro ε pos
    obtain ⟨B,low,b⟩ := truncate p.reverse_cut pos
    exact ⟨B,low,fun _ => b⟩
  obtain ⟨t,ht,u⟩ := ac.small hη
  let M := (Fintype.card (K → Fin 7):ℝ)
  let D := max 1 (M/t)
  have d : 1 ≤ D := le_max_left _ _
  have z := zero_lt_one.trans_le d
  refine ⟨D,d,fun C future L hL => (u () _ (caught_meas C _ fun U =>
    complete_sub hL _ (alarm_known _ _ _ _ U)) ?_).le⟩
  apply (splice_alarm p C L future hL z).trans
  rw [div_le_iff₀ z,mul_comm]
  exact (div_le_iff₀ ht).mp (le_max_right 1 (M/t))

end CutOverlaps.Dictionary.Past
