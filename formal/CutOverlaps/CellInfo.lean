import CutOverlaps.Flags
import CutOverlaps.Coordinates

/-! Elementary identities for finite readings. Conditional
information is in bits and retains the total mass of the
underlying finite measure. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω]

def blank (Ω : Type*) [MeasurableSpace Ω] : Cells Ω :=
  byLabel (fun _ => ()) (by intro u; simp) ((Set.finite_univ).subset (subset_univ _))

@[simp] theorem blank_at (x : Ω) : (blank Ω).atPoint x = univ := by
  ext
  simp [blank,byLabel]

theorem pair_unit (X : Cells Ω) : (blank Ω).pair X = X := by
  apply Cells.ext
  intro x
  simp [pair]

theorem pair_comm (X Y : Cells Ω) : X.pair Y = Y.pair X :=
  Cells.ext fun _ => inter_comm _ _

theorem pair_assoc (X Y Z : Cells Ω) : (X.pair Y).pair Z = X.pair (Y.pair Z) :=
  Cells.ext fun _ => inter_assoc _ _ _

theorem regroup (X Y Z : Cells Ω) : (X.pair Y).pair Z = (X.pair Z).pair Y :=
  Cells.ext fun _ => by simp only [pair,inter_assoc,inter_comm,inter_left_comm]

theorem absorbed {X Y : Cells Ω} (h : X.refines Y) : X.pair Y = X :=
  Cells.ext fun x => inter_eq_left.mpr (h x)

theorem under {X Y : Cells Ω} (h : X.refines Y) (R : Cells Ω) :
    (R.pair X).refines (R.pair Y) := (R.fst X).pair ((R.snd X).trans h)

variable (μ : Measure Ω) [IsFiniteMeasure μ]

def cmi (X Y R : Cells Ω) :=
  entropy μ univ X R - entropy μ univ X (R.pair Y)

theorem cmi_nonneg (X Y R : Cells Ω) : 0 ≤ cmi μ X Y R :=
  sub_nonneg.mpr (entropy_mono μ MeasurableSet.univ X (R.fst Y))

theorem cmi_symm (X Y R : Cells Ω) : cmi μ X Y R = cmi μ Y X R := by
  unfold cmi
  linarith only [balance μ univ X R Y]

theorem cmi_le_entropy (X Y R : Cells Ω) :
    cmi μ X Y R ≤ entropy μ univ X R :=
  sub_le_self _ (entropy_nonneg μ MeasurableSet.univ _ _)

omit [IsFiniteMeasure μ] in
theorem cmi_chain (X Y Z R : Cells Ω) :
    cmi μ X (Y.pair Z) R = cmi μ X Y R + cmi μ X Z (R.pair Y) := by
  unfold cmi
  rw [pair_assoc]
  ring

theorem cmi_add (X Y Z R : Cells Ω) :
    cmi μ X Y R ≤ cmi μ X Z R + cmi μ X Y (R.pair Z) := by
  rw [←cmi_chain,pair_comm Z Y,cmi_chain]
  exact le_add_of_nonneg_right (cmi_nonneg _ _ _ _)

theorem cmi_weaken {X Y Z R : Cells Ω} (seen : (R.pair Z).refines X) :
    cmi μ X Y R ≤ cmi μ Z Y R := by
  rw [cmi_symm,cmi_symm μ Z]
  exact sub_le_sub_left (entropy_mono μ MeasurableSet.univ Y ((R.fst Z).pair seen)) _

theorem cmi_right {X Y Z R : Cells Ω} (seen : (R.pair Z).refines Y) :
    cmi μ X Y R ≤ cmi μ X Z R := by
  rw [cmi_symm,cmi_symm μ X]
  exact cmi_weaken μ seen

theorem cmi_given {X Y R F : Cells Ω} (known : (R.pair X).refines F) :
    cmi μ X Y (R.pair F) ≤ cmi μ X Y R := by
  rw [cmi_symm,cmi_symm μ X Y R,cmi,cmi,regroup,absorbed known]
  exact sub_le_sub (entropy_mono μ MeasurableSet.univ Y (R.fst F)) le_rfl

theorem cmi_report {X Y F : Cells Ω} (known : X.refines F) :
    cmi μ X Y F ≤ cmi μ X Y (blank Ω) := by
  simpa only [pair_unit] using cmi_given (X := X) (Y := Y) (F := F) μ
    (show ((blank Ω).pair X).refines F from (snd _ _).trans known)

theorem observe_cost (X R A B : Cells Ω) :
    entropy μ univ X (R.pair A) ≤
      entropy μ univ X (R.pair B) + entropy μ univ B (R.pair A) := by
  have a := cmi_le_entropy μ B X (R.pair A)
  rw [cmi_symm,cmi,regroup] at a
  exact (sub_le_iff_le_add'.mp a).trans (add_le_add
    (entropy_mono μ MeasurableSet.univ _ (fst _ _)) le_rfl)

end CutOverlaps.Cells
