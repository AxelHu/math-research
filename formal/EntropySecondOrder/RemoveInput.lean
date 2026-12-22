import EntropySecondOrder.Noise

/-!
# Relabeling fibres and omitting the first input
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

theorem reindex {α β : Type*} (e : α ≃ β) {w : α → ℝ} {v : β → ℝ}
    {X : α → ℤ} {Y : β → ℤ} (hw : ∀ a, w a = v (e a)) (hX : ∀ a, X a = Y (e a)) :
    countableEntropy w X = countableEntropy v Y := by
  classical
  have hm (a) : countableAtom w X a = countableAtom v Y (e a) := by
    unfold countableAtom
    rw [← e.tsum_eq]
    refine tsum_congr fun b => ?_
    simp only [hX,hw]
    split_ifs <;> rfl
  unfold countableEntropy
  rw [← e.tsum_eq]
  exact tsum_congr fun a => by rw [hm,hw]

namespace Noise
variable {α : Type*} [Fintype α] (P : Noise α) {s : ℝ}

theorem drop (hs : 0 < s) (T : α → ℤ) :
    countableEntropy (P.joint s) (fun z => T z.1) = countableEntropy P.p T := by
  classical
  have hm (z : α × ℤ) :
      countableAtom (P.joint s) (fun b => T b.1) z = countableAtom P.p T z.1 := by
    have h := countableAtom_summable _ (fun b : α × ℤ => T b.1)
      (P.joint_pos hs) (P.joint_total hs) z
    rw [countableAtom,h.tsum_prod,countableAtom]
    refine tsum_congr fun a => ?_
    by_cases ha : T a = T z.1
    · simp only [ha,if_true,joint,tsum_mul_left,(lattice_total hs).tsum_eq,mul_one]
    · simp [ha]
  have h := countableEntropy_summable _ (fun b : α × ℤ => T b.1) (P.joint_pos hs)
    (P.joint_total hs) (P.joint_finite hs)
  rw [countableEntropy,h.tsum_prod,countableEntropy]
  refine tsum_congr fun a => ?_
  simp only [joint,hm,tsum_mul_right,tsum_mul_left,(lattice_total hs).tsum_eq,mul_one]

end Noise
end EntropySecondOrder.Example
