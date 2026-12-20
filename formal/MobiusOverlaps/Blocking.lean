import MobiusOverlaps.Positivity

/-! Fixed-length blocking retains the original spellings. Blocks
are read on the two-sided index set including negative indices. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts

variable {A : Type*}

def groupWords (n : ℕ) (x : Path A) : Path (Word A n) :=
  fun j i => x (j*n + i.val)

theorem group_shift (n : ℕ) (b : ℤ) : shift b ∘ groupWords (A := A) n =
    groupWords n ∘ shift (b*n) := by
  funext x j i
  simp only [Function.comp_apply,shift,groupWords]
  congr 1
  ring

theorem group_splice (n : ℕ) : splice 0 ∘ Prod.map (groupWords (A := A) n) (groupWords n) =
    groupWords n ∘ splice 0 := by
  funext x j i
  by_cases h : j < 0
  · have b : j*n + (i.val:ℤ) < 0 := by
      have a := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) (Int.natCast_nonneg n)
      nlinarith [show (i.val:ℤ) < n by omega]
    simp [groupWords,splice,h,b]
  · have b : ¬j*n + (i.val:ℤ) < 0 := not_lt.mpr
      (add_nonneg (mul_nonneg (not_lt.mp h) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    simp [groupWords,splice,h,b]

variable [MeasurableSpace A]

theorem group_measurable (n : ℕ) : Measurable (groupWords (A := A) n) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _)

namespace Process

variable (p : Process A)

theorem blocked_joint (n : ℕ) : joint (p.law.map (groupWords n)) 0 =
    (joint p.law 0).map (groupWords n) := by
  rw [joint,joint,Measure.map_prod_map _ _ (group_measurable _) (group_measurable _),
    Measure.map_map (measurable_splice _) ((group_measurable _).prodMap (group_measurable _)),
    group_splice,Measure.map_map (group_measurable _) (measurable_splice _)]

def blocked (n : ℕ) : Process (Word A n) where
  law := p.law.map (groupWords n)
  prob := Measure.isProbabilityMeasure_map (group_measurable n).aemeasurable
  stationary := by
    intro b
    rw [Measure.map_map (measurable_shift _) (group_measurable _),group_shift,
      ←Measure.map_map (group_measurable _) (measurable_shift _),p.stationary]
  cut := by
    rw [p.blocked_joint]
    exact p.cut.map (group_measurable n)

theorem positive_blocks [MeasurableSingletonClass A] [Finite A] (hp : p.Positive)
    (n : ℕ) : (p.blocked n).Positive := by
  intro v
  change 0 < (p.law.map (groupWords n)).real {x | x 0 = v}
  have m : MeasurableSet {x : Path (Word A n) | x 0 = v} :=
    (show Measurable (fun x : Path (Word A n) => x 0) from measurable_pi_apply _) (measurableSet_singleton v)
  rw [measureReal_def,Measure.map_apply (group_measurable _) m]
  have e : groupWords n ⁻¹' {x : Path (Word A n) | x 0 = v} = cylinder 0 v := by
    ext x
    have eq : groupWords n x 0 = block 0 n x := by funext i; simp [groupWords,block]
    exact show groupWords n x 0 = v ↔ block 0 n x = v by rw [eq]
  rw [e]
  exact p.cylinder_pos hp v

end Process
end MobiusOverlaps.Cuts
