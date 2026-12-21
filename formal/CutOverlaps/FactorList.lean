import CutOverlaps.SplitUniform

/-! A finite label recording all consecutive block
linear parts in their original order. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine

variable {A E : Type*} [Nonempty A] [AddCommMonoid E]
    (f : A → AddMonoid.End E) (b t : ℕ)

theorem read_factor (x : Path A) (i : Fin t) :
    factors f b t (block 0 (t*b) x) i = multiply f b (shift ↑(i.val*b) x) := by
  apply multiply_depends
  funext k
  have h := Nat.mul_le_mul_right b (show i.val+1 ≤ t from i.isLt)
  rw [Nat.succ_mul] at h
  have lt : i.val*b + k.val < t*b := by omega
  have same := congrFun (read_extend (block 0 (t*b) x)) ⟨i.val*b+k.val,lt⟩
  simpa only [block,shift,Nat.cast_zero,zero_add,add_zero,Nat.cast_add,add_comm] using same

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def record : Cells (Path A) :=
  Cells.byLabel (fun x => factors f b t (block 0 (t*b) x))
    (fun z => prefix_measurable (fun w => factors f b t w = z))
    ((finite_range (factors f b t)).subset (by
      rintro _ ⟨x,rfl⟩
      exact mem_range_self _))

theorem readings (x y : Path A) :
    y ∈ (record f b t).atPoint x ↔
      ∀ i : Fin t, multiply f b (shift ↑(i.val*b) y) = multiply f b (shift ↑(i.val*b) x) := by
  change factors f b t (block 0 (t*b) y) = factors f b t (block 0 (t*b) x) ↔ _
  rw [funext_iff]
  simp only [read_factor]

theorem refine :
    ((record f b t).pair ((productLabel f b).pull (shift ↑(t*b))
      (measurable_shift _))).refines (record f b (t+1)) := by
  intro x y h
  apply (readings f b (t+1) x y).mpr
  intro i
  by_cases lt : i.val < t
  · exact (readings f b t x y).mp h.1 ⟨i.val,lt⟩
  have eq : i.val = t := by omega
  rw [eq]
  exact (product_eq f b _ _).mp h.2

end CutOverlaps.Dictionary.Affine
