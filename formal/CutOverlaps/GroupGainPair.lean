import CutOverlaps.GroupGainInput
import CutOverlaps.PacketWiring

/-! Information carried by independent integer labels. The product
space keeps the original samples, with no injectivity assumption on
either reading and with arbitrary atoms of mass zero. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain
open Dictionary Cells

variable {X Y : Type*}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

abbrev cost {I : Type*} (μ : Measure X) [IsFiniteMeasure μ] (u : X → I) :=
  Dictionary.price μ u

theorem cost_nonneg {I : Type*} (u : X → I) : 0 ≤ cost μ u :=
  entropy_nonneg μ MeasurableSet.univ _ _

theorem cost_map {I : Type*} {π : X → Y} (mp : MeasurePreserving π μ ν) (v : Y → I) :
    cost μ (fun x => v (π x)) = cost ν v := by
  have h := read_entropy mp.measurable μ (label v) (blank Y)
  rw [mp.map_eq] at h
  exact h

theorem cost_pair (u : X → ℤ) (v : Y → ℤ) :
    cost (μ.prod ν) (fun z => (u z.1, v z.2)) = cost μ u + cost ν v := by
  let U := label (fun z : X × Y => u z.1)
  let V := label (fun z : X × Y => v z.2)
  have paired : label (fun z : X × Y => (u z.1, v z.2)) = U.pair V := by
    apply Cells.ext
    intro z
    ext w
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  have independent : Separate (μ.prod ν) V U := Packet.independent_labels μ ν u v
  have h := independent.zero
  rw [cmi,pair_unit,sub_eq_zero] at h
  unfold cost
  rw [← Packet.fst_price μ ν u, ← Packet.snd_price μ ν v]
  unfold Dictionary.price
  rw [paired,Shared.chain,pair_unit,← h]

theorem given_right {I J : Type*} (f : X × Y → I) (u : X → J)
    (agree : ∀ x x' y, f (x,y) = f (x',y) ↔ u x = u x') :
    entropy (μ.prod ν) univ (label f) (label Prod.snd) = cost μ u := by
  let C := label (Prod.snd : X × Y → Y)
  let U := label (fun z : X × Y => u z.1)
  have h : Separate (μ.prod ν) U C := by
    have e := Packet.independent_labels μ ν u id
    intro x
    rw [inter_comm,mul_comm]
    exact e x
  have c := h.zero
  rw [cmi,pair_unit,sub_eq_zero] at c
  unfold cost
  rw [← Packet.fst_price μ ν u]
  change entropy _ univ _ C = entropy _ univ U (blank _)
  rw [c]
  have ep : C.pair (label f) = C.pair U := by
    apply Cells.ext
    rintro ⟨x,y⟩
    ext ⟨x',y'⟩
    change y' = y ∧ f (x',y') = f (x,y) ↔ y' = y ∧ u x' = u x
    apply and_congr_right
    rintro rfl
    exact agree _ _ _
  simp only [entropy,score,ep]

theorem given_left {I J : Type*} (f : X × Y → I) (v : Y → J)
    (agree : ∀ y y' x, f (x,y) = f (x,y') ↔ v y = v y') :
    entropy (μ.prod ν) univ (label f) (label Prod.fst) = cost ν v := by
  let C := label (Prod.fst : X × Y → X)
  let V := label (fun z : X × Y => v z.2)
  have h : Separate (μ.prod ν) V C := Packet.independent_labels μ ν id v
  have c := h.zero
  rw [cmi,pair_unit,sub_eq_zero] at c
  unfold cost
  rw [← Packet.snd_price μ ν v]
  change entropy _ univ _ C = entropy _ univ V (blank _)
  rw [c]
  have ep : C.pair (label f) = C.pair V := by
    apply Cells.ext
    rintro ⟨x,y⟩
    ext ⟨x',y'⟩
    change x' = x ∧ f (x',y') = f (x,y) ↔ x' = x ∧ v y' = v y
    apply and_congr_right
    rintro rfl
    exact agree _ _ _
  simp only [entropy,score,ep]

theorem shift (u : X → ℤ) (v : Y → ℤ) :
    entropy (μ.prod ν) univ (label (fun z => u z.1 + v z.2)) (label Prod.snd) =
      cost μ u :=
  given_right μ ν _ u (by intros; exact add_left_inj _)

def joined (u : X → ℤ) (v : Y → ℤ) :=
  cost (μ.prod ν) (fun z => u z.1 + v z.2)

theorem joined_ge (u : X → ℤ) (v : Y → ℤ) : cost μ u ≤ joined μ ν u v := by
  rw [← shift μ ν u v]
  apply entropy_mono _ MeasurableSet.univ
  intro x
  rw [blank_at]
  exact subset_univ _

end CutOverlaps.GroupGain
