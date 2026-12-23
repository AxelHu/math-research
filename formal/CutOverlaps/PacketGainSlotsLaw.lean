import CutOverlaps.PacketGainSlotsRow

/-! Slot choices are retained in the record, with no quotient
by map equality. In particular, zero-mass choices pose no issue. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace SlotLaw
open Line

structure Template (S : SlotLaw G) (o : Source K) (r : Original G o) where
  T : Type
  [finite : Fintype T]
  build : T × Word S.A o.slots ≃ o.A
  mass : T → ℝ
  nonneg : ∀ t, 0 ≤ mass t
  weight : ∀ t v, o.ν.real {build (t,v)} = mass t * Iid.weight S.ν v
  placed : ∀ t, S.Placed (fun v => r.piece (build (t,v)))

attribute [instance] Template.finite

def Admits (S : SlotLaw G) (o : Source K) (r : Original G o) : Prop :=
  Nonempty (Template S o r)

theorem one (S : SlotLaw G) (n : ℕ) :
    ∑ v : Word S.A n, Iid.weight S.ν v = 1 := by
  simpa using (Iid.average S.ν n (fun _ => (1:ℝ))).symm

theorem weight_rows (S : SlotLaw G) (v : Word S.A (m*n)) :
    (∏ i : Fin m, Iid.weight S.ν (slice v i)) = Iid.weight S.ν v := by
  have all := finProdFinEquiv.prod_comp (fun i : Fin (m*n) => S.ν.real {v i})
  rw [Fintype.prod_prod_type] at all
  exact all

theorem row_weight (o : Source K) (v : Word o.A m) :
    (Clock.row o m).real {v} = Iid.weight o.ν v := by
  rw [measureReal_def,Clock.row,Angles.marginal,Measure.map_apply
    (measurable_block 0 m) (measurableSet_singleton _)]
  exact Iid.probability o.ν v

namespace Template
variable {S : SlotLaw G} {o : Source K} {r : Original G o} (t : Template S o r)

theorem total : ∑ x, t.mass x = 1 := by
  have all : ∑ a : o.A, o.ν.real {a} = 1 := by
    simp
  rw [← t.build.sum_comp (fun a => o.ν.real {a}),Fintype.sum_prod_type] at all
  simpa only [t.weight,← Finset.mul_sum,one,mul_one] using all

theorem free : Factors o.ν (fun a => (t.build.symm a).1) (fun a => (t.build.symm a).2)
    t.mass (Iid.weight S.ν) := by
  intro x v
  have singleton : {a | (t.build.symm a).1 = x ∧ (t.build.symm a).2 = v} =
      ({t.build (x,v)} : Set o.A) := by
    ext a
    change _ ↔ a = t.build _
    rw [← t.build.symm_apply_eq]
    rw [Prod.ext_iff]
    rfl
  rw [singleton]
  exact t.weight x v

end Template
end SlotLaw
end DistinctPressure.PacketGain
