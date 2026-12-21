import CutOverlaps.CellInfo

/-! Passing from the test observation to a finer grid, then
adding the past and expanding into individual letters. Only finite
readings occur. The past, tail and shift may be refined freely. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem cmi_full (X Y R : Cells Ω) :
    cmi μ X Y R ≤ cmi μ Y (R.pair X) (blank Ω) := by
  rw [cmi_symm μ X Y R,cmi_chain,pair_unit]
  exact le_add_of_nonneg_left (cmi_nonneg _ _ _ _)

theorem cmi_first {W F : Cells Ω} (wf : W.refines F) (J S Y B : Cells Ω) :
    cmi μ W ((J.pair S).pair B) F ≤
      cmi μ W ((J.pair S).pair Y) (blank Ω) +
        entropy μ univ B (F.pair ((J.pair S).pair Y)) := by
  have a := cmi_add μ W B Y (F.pair (J.pair S))
  have b := cmi_report (Y := (J.pair S).pair Y) μ wf
  have d := cmi_le_entropy μ B W ((F.pair (J.pair S)).pair Y)
  rw [cmi_symm] at d
  rw [cmi_chain] at b ⊢
  rw [←pair_assoc F (J.pair S) Y]
  linarith only [a,b,d]

theorem cmi_enlarge {W F : Cells Ω} (wf : W.refines F) (J S B Z : Cells Ω) :
    cmi μ W Z (F.pair ((J.pair S).pair B)) ≤
      cmi μ (W.pair J) Z (S.pair B) := by
  rw [cmi_symm,cmi_symm μ (W.pair J),cmi,cmi]
  apply sub_le_sub
  · exact entropy_mono _ MeasurableSet.univ _ fun _ _ h => ⟨h.2.1.2,h.2.2⟩
  · exact entropy_mono _ MeasurableSet.univ _ fun x _ h =>
      ⟨⟨wf x h.2.1,⟨h.2.2,h.1.1⟩,h.1.2⟩,h.2.1⟩

theorem cmi_observation {W F : Cells Ω} (wf : W.refines F) (J S Y B Z P : Cells Ω) :
    cmi μ W ((J.pair S).pair Z) F ≤
      cmi μ W ((J.pair S).pair Y) (blank Ω) +
      entropy μ univ B (F.pair ((J.pair S).pair Y)) +
      cmi μ P ((S.pair B).pair (W.pair J)) (blank Ω) +
      cmi μ (W.pair J) Z ((P.pair S).pair B) := by
  have a : cmi μ W ((J.pair S).pair Z) F ≤
      cmi μ W (((J.pair S).pair B).pair Z) F :=
    cmi_right μ (fun _ _ h => ⟨h.2.1.1,h.2.2⟩)
  rw [cmi_chain μ W ((J.pair S).pair B)] at a
  have b := cmi_first μ wf J S Y B
  have d := cmi_enlarge μ wf J S B Z
  have z := cmi_add μ (W.pair J) Z P (S.pair B)
  have p := cmi_full μ (W.pair J) P (S.pair B)
  rw [pair_comm (S.pair B) P,←pair_assoc P S B] at z
  linarith only [a,b,d,z,p]

theorem letter_grid (A R L H : Cells Ω) {B Z : Cells Ω} (nest : Z.refines B) :
    cmi μ A Z (R.pair B) ≤
      (entropy μ univ A (R.pair L) - entropy μ univ A (R.pair H)) +
        entropy μ univ L (R.pair B) + entropy μ univ Z (R.pair H) := by
  have a := observe_cost μ A R B L
  have b := observe_cost μ A R H Z
  rw [cmi,regroup,absorbed ((R.snd Z).trans nest)]
  linarith only [a,b]

end CutOverlaps.Cells
