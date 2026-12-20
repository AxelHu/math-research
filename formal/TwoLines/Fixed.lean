import TwoLines.Contraction
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fixed points of one and two letters

The Banach theorem is applied on the closed square. Strict containment
places the resulting periodic points in the open square.
-/

namespace TwoLines

noncomputable section

open scoped NNReal

theorem exists_fixed_of_mapsTo {g : ℂ → ℂ} {c : ℝ≥0} (hc : c < 1)
    (hm : Set.MapsTo g box U) (hl : LipschitzOnWith c g box) :
    ∃ z ∈ U, g z = z := by
  have hb := hm.mono_right U_subset_box
  have hcon : ContractingWith c (hb.restrict g box box) :=
    ⟨hc, fun x y => hl x.2 y.2⟩
  obtain ⟨z, hz, he, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_box.isComplete hb hcon (U_subset_box zero_mem_U) (edist_ne_top _ _)
  change g z = z at he
  exact ⟨z, he ▸ hm hz, he⟩

variable {N : ℕ} [NeZero N]

theorem exists_fixed (i : Letter N) : ∃ z ∈ U, f i z = z := by
  apply exists_fixed_of_mapsTo (c := 1/20) _ _ (f_lipschitzOnWith i)
  · norm_num
  · exact fun _ hz => f_mem_U i hz

theorem exists_fixed_pair (i j : Letter N) : ∃ z ∈ U, f i (f j z) = z := by
  have hj : Set.MapsTo (f j) box box := fun _ hz => f_mem_box j hz
  have hi : Set.MapsTo (f i) box U := fun _ hz => f_mem_U i hz
  exact exists_fixed_of_mapsTo (by norm_num) (hi.comp hj)
    ((f_lipschitzOnWith i).comp (f_lipschitzOnWith j) hj)

theorem H_f_im_le (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    |(H (f i z)).im| ≤ 1/2 * |(H z).im| := by
  rw [H_f i hz]
  exact (T_im_le i (H_norm_box hz).le).trans
    (mul_le_mul_of_nonneg_right (by linarith [eps_le N]) (abs_nonneg _))

theorem fixed_H_real (i : Letter N) {z : ℂ} (hz : z ∈ box) (heq : f i z = z) :
    (H z).im = 0 := by
  have h := H_f_im_le i hz
  rw [heq] at h
  exact abs_eq_zero.mp (by linarith [abs_nonneg (H z).im])

theorem fixed_pair_H_real (i j : Letter N) {z : ℂ} (hz : z ∈ box)
    (heq : f i (f j z) = z) : (H z).im = 0 := by
  have h := H_f_im_le i (f_mem_box j hz)
  rw [heq] at h
  exact abs_eq_zero.mp (by linarith [H_f_im_le j hz, abs_nonneg (H z).im])

end
end TwoLines
