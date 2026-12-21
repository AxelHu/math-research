import CommonStates.Product

/-!
# Common readouts of a pair

The arguments work on arbitrary measurable sample spaces. In particular
the two half-lines need not be equipped with countably generated fields.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v w z

variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]

structure Readout (p : Measure (X × Y)) (S : Type w) [MeasurableSpace S] where
  left : X → S
  right : Y → S
  mLeft : Measurable left
  mRight : Measurable right
  agree : ∀ᵐ x ∂p, left x.1 = right x.2

namespace Readout

variable {p : Measure (X × Y)}

def comp (a : Readout p S) (f : S → T) (hf : Measurable f) : Readout p T where
  left x := f (a.left x)
  right y := f (a.right y)
  mLeft := hf.comp a.mLeft
  mRight := hf.comp a.mRight
  agree := by
    filter_upwards [a.agree] with x hx
    rw [hx]

def pair (a : Readout p S) (b : Readout p T) : Readout p (S × T) where
  left x := (a.left x, b.left x)
  right y := (a.right y, b.right y)
  mLeft := a.mLeft.prodMk b.mLeft
  mRight := a.mRight.prodMk b.mRight
  agree := by
    filter_upwards [a.agree, b.agree] with x hx hy
    rw [hx, hy]

def diagonal (a : Readout p S) : Set (X × Y) := {x | a.left x.1 = a.right x.2}

def cost (a : Readout p S) : ℝ := (p.fst.prod p.snd).real a.diagonal

theorem measurable_diagonal [MeasurableEq S] (a : Readout p S) :
    MeasurableSet a.diagonal :=
  measurableSet_eq_fun (a.mLeft.comp measurable_fst) (a.mRight.comp measurable_snd)

abbrev Codes := ℕ → ℕ

def gather (f : ℕ → Readout p Codes) : Readout p Codes where
  left x i := (f i.unpair.1).left x i.unpair.2
  right y i := (f i.unpair.1).right y i.unpair.2
  mLeft := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.unpair.2).comp (f i.unpair.1).mLeft
  mRight := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.unpair.2).comp (f i.unpair.1).mRight
  agree := by
    have h : ∀ᵐ x ∂p, ∀ n, (f n).left x.1 = (f n).right x.2 :=
      ae_all_iff.mpr fun n => (f n).agree
    filter_upwards [h] with x hx
    funext i
    rw [hx]

theorem gather_subset (f : ℕ → Readout p Codes) (n : ℕ) :
    (gather f).diagonal ⊆ (f n).diagonal := by
  intro x hx
  change (f n).left x.1 = (f n).right x.2
  funext i
  have h := congrFun (show (gather f).left x.1 = (gather f).right x.2 from hx) (n.pair i)
  simpa [gather, Nat.unpair_pair] using h

def IsMinimal (a : Readout p Codes) : Prop :=
  ∀ b : Readout p Codes, a.cost ≤ b.cost

theorem minimal_exists (p : Measure (X × Y)) [IsProbabilityMeasure p] :
    ∃ a : Readout p Codes, a.IsMinimal := by
  let f₀ : Readout p Codes :=
    ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const,
      Eventually.of_forall fun _ => rfl⟩
  let D := range (cost (p := p) (S := Codes))
  have hne : D.Nonempty := ⟨_, f₀, rfl⟩
  have hbd : BddBelow D := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact measureReal_nonneg
  obtain ⟨u, _, hlim, hu⟩ := exists_seq_tendsto_sInf hne hbd
  choose f hf using hu
  refine ⟨gather f, fun b => ?_⟩
  have hlow : (gather f).cost ≤ sInf D := by
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    rw [← hf n]
    exact measureReal_mono (gather_subset f n)
  exact hlow.trans (csInf_le hbd (show b.cost ∈ D from ⟨b, rfl⟩))

end Readout

end CommonStates
