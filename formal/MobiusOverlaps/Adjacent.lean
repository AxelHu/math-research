import MobiusOverlaps.NullSections

/-! Adjacent independent cuts have the same null sets. On a
countable alphabet the realized symbol has positive marginal
mass almost surely. There is no full-support assumption here. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] [Countable A] (p : Process A)

theorem own_symbol (b : ℤ) : ∀ᵐ x ∂p.law, p.law {u | u b = x b} ≠ 0 := by
  have h (c : A) : ∀ᵐ x ∂p.law, x b = c → p.law {u | u b = c} ≠ 0 := by
    by_cases z : p.law {u | u b = c} = 0
    · have t : ∀ᵐ x ∂p.law, x b ≠ c := by
        rw [ae_iff]
        simpa only [not_not,ne_eq] using z
      exact t.mono fun _ hx e => False.elim (hx e)
    · exact Filter.Eventually.of_forall fun _ _ => z
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx _ rfl

theorem adjacent_forward (b : ℤ) : joint p.law (b+1) ≪ joint p.law b := by
  refine Measure.AbsolutelyContinuous.mk fun S hs h => ?_
  rw [p.joint_null _ hs] at h ⊢
  filter_upwards [h,p.own_symbol b] with x hx pos
  have hm : MeasurableSet {y | splice b (x,y) ∈ S} :=
    hs.preimage ((measurable_splice b).comp (measurable_const.prodMk measurable_id))
  refine p.left_pair_null (b := b+1) pos hm hx ?_
  intro u hu y hy
  have e : splice b (x,splice (b+1) (u,y)) = splice (b+1) (x,y) := by
    funext j
    change u b = x b at hu
    by_cases a : j < b
    · simp [splice,a,show j < b+1 by omega]
    · by_cases d : j = b
      · subst j
        simp [splice,hu]
      · simp [splice,a,show ¬j < b+1 by omega]
  exact show splice b (x,splice (b+1) (u,y)) ∈ S by rw [e]; exact hy

theorem adjacent_backward (b : ℤ) : joint p.law b ≪ joint p.law (b+1) := by
  refine Measure.AbsolutelyContinuous.mk fun S hs h => ?_
  rw [p.joint_null_right _ hs] at h ⊢
  filter_upwards [h,p.own_symbol b] with y hy pos
  have hm : MeasurableSet {x | splice (b+1) (x,y) ∈ S} :=
    hs.preimage ((measurable_splice _).comp (measurable_id.prodMk measurable_const))
  refine p.right_pair_null (b := b) pos hm hy ?_
  intro x hx u hu
  have e : splice (b+1) (splice b (x,u),y) = splice b (x,y) := by
    funext j
    change u b = y b at hu
    by_cases a : j < b
    · simp [splice,a,show j < b+1 by omega]
    · by_cases d : j = b
      · subst j
        simp [splice,hu]
      · simp [splice,a,show ¬j < b+1 by omega]
  exact show splice (b+1) (splice b (x,u),y) ∈ S by rw [e]; exact hx

end MobiusOverlaps.Cuts.Process
