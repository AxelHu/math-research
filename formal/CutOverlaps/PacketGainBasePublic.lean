import CutOverlaps.PacketGainBaseLabel

/-! Reverse expansion of one three-segment record. Public data
may include the separated segment's auxiliary label. The middle
record need not itself be reconstructed in full. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open Dictionary

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W X Y P R T V : Cells Ω}

theorem free_label (free : Separate μ X Y) (target : X.refines T) (given : Y.refines P) :
    entropy μ univ T P = entropy μ univ T (blank _) := by
  have first := cmi_weaken (R := blank Ω) (Z := X) (Y := Y) μ ((snd _ _).trans target)
  have second := cmi_right (R := blank Ω) (Z := Y) (X := T) μ ((snd _ _).trans given)
  have same := le_antisymm ((second.trans first).trans_eq free.zero)
    (cmi_nonneg μ T P (blank _))
  rw [cmi,pair_unit,sub_eq_zero] at same
  exact same.symm

theorem public_cost (free : Separate μ W (P.pair (X.pair Y)))
    (later : Separate μ Y (P.pair X)) (target : W.refines R)
    (middle : (P.pair X).refines T) (last : Y.refines V) :
    entropy μ univ (base R (P.pair T) V) (blank _) =
      entropy μ univ P (blank _) + entropy μ univ R (P.pair (X.pair Y)) +
        entropy μ univ T (P.pair Y) + entropy μ univ V P := by
  have px : (P.pair (X.pair Y)).refines (P.pair X) :=
    (fst _ _).pair ((snd _ _).trans (fst _ _))
  have all : (P.pair (X.pair Y)).refines ((P.pair T).pair V) :=
    ((fst _ _).pair (px.trans middle)).pair (((snd _ _).trans (snd _ _)).trans last)
  have tag : (P.pair X).refines (P.pair T) := (fst _ _).pair middle
  have split := free_label μ later (show Y.refines Y from fun _ => Subset.rfl) tag
  have nil : cmi μ Y (P.pair T) (blank _) = 0 := by rw [cmi,pair_unit,split,sub_self]
  rw [cmi_chain,pair_unit,cmi_symm μ Y T] at nil
  have eq : entropy μ univ T (P.pair Y) = entropy μ univ T P := by
    have z := cmi_nonneg μ Y P (blank _)
    have w := cmi_nonneg μ T Y P
    have empty : cmi μ T Y P = 0 := by linarith only [nil,z,w]
    rw [cmi,sub_eq_zero] at empty
    exact empty.symm
  rw [base,Cells.pair_comm R,Shared.chain,pair_unit,
    free_label μ free target all,free_label μ free target
      (show (P.pair (X.pair Y)).refines (P.pair (X.pair Y)) from fun _ => Subset.rfl),
    Shared.chain,pair_unit,free_label μ later last tag,free_label μ later last (fst _ _),
    Shared.chain,pair_unit,eq]
  ring
end

variable {A B C D I J K' E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A]

theorem pair_label (f : A → B) (g : A → C) :
    label (fun a => (f a,g a)) = (label f).pair (label g) := by
  apply Cells.ext
  intro a
  ext b
  change (f b,g b) = (f a,g a) ↔ f b = f a ∧ g b = g a
  simp only [Prod.mk.injEq]

theorem public_price (ν : Measure A) [IsProbabilityMeasure ν]
    (u : A → B) (publicData : A → E) (X₂ : A → C) (X₃ : A → D)
    (R₁ : A → I) (R₂ : A → J) (R₃ : A → K')
    (free : Separate ν (label u) (label (fun a => (publicData a,X₂ a,X₃ a))))
    (later : Separate ν (label X₃) (label (fun a => (publicData a,X₂ a))))
    (target : (label u).refines (label R₁))
    (middle : (label (fun a => (publicData a,X₂ a))).refines (label R₂))
    (last : (label X₃).refines (label R₃)) :
    Dictionary.price ν (tripleLabel R₁ (fun a => (publicData a,R₂ a)) R₃) =
      Dictionary.price ν publicData +
      entropy ν univ (label R₁) (label (fun a => (publicData a,X₂ a,X₃ a))) +
      entropy ν univ (label R₂) (label (fun a => (publicData a,X₃ a))) +
      entropy ν univ (label R₃) (label publicData) := by
  rw [pair_label publicData (fun a => (X₂ a,X₃ a)),pair_label X₂ X₃] at free
  rw [pair_label publicData X₂] at later middle
  unfold Dictionary.price
  rw [pair_label publicData (fun a => (X₂ a,X₃ a)),pair_label X₂ X₃,pair_label publicData X₃]
  unfold tripleLabel
  rw [pair_label R₁ _,pair_label (fun a => (publicData a,R₂ a)) R₃,pair_label publicData R₂]
  exact public_cost ν free later target middle last

end DistinctPressure.PacketGain
