import WeightedSpectrum.FourLattice

/-! Charge a compressed prefix by the probabilities of its low and
neutral letters. This argument includes every arrangement of the
record lows, without charging the Dyck shapes. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset Letter
open scoped Classical

theorem weight_nonneg {f : Letter → ℝ} (hf : ∀ e, 0 ≤ f e) (w : Word) :
    0 ≤ weight f w := by
  induction w with
  | nil => simp
  | cons e w ih => exact mul_nonneg (hf e) ih

theorem level_subprob {f : Letter → ℝ} (hf : ∀ e, 0 ≤ f e)
    (ht : ∑ e ∈ alphabet, f e ≤ 1) (n : ℕ) :
    ∑ w ∈ level n, weight f w ≤ 1 := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    rw [level_step]
    simp only [weight_cons, ← mul_sum, ← sum_mul]
    exact mul_le_one₀ ht (sum_nonneg fun _ _ => weight_nonneg hf _) ih

structure Costs (S : System) where
  U : ℝ
  V : ℝ
  u_two : 2 ≤ U
  v_one : 1 ≤ V
  v_le : V ≤ S.a
  test : 2/U + 1/V ≤ 1

namespace Costs
variable {S : System} (C : Costs S)

theorem u_pos : 0 < C.U := by linarith [C.u_two]
theorem v_pos : 0 < C.V := by linarith [C.v_one]

@[simp] def budget : Letter → ℝ
  | high => C.U^S.k/C.V
  | low => C.V
  | bit _ => C.U

theorem budget_pos (e : Letter) : 0 < C.budget e := by
  have := C.u_pos
  have := C.v_pos
  cases e <;> simp only [budget] <;> positivity

@[simp] def aux : Letter → ℝ
  | high => 0
  | low => 1/C.V
  | bit _ => 1/C.U

theorem aux_nonneg (e : Letter) : 0 ≤ C.aux e := by
  have := C.u_pos
  have := C.v_pos
  cases e <;> simp only [aux] <;> positivity

theorem aux_sum : ∑ e ∈ alphabet, C.aux e ≤ 1 := by
  rw [alphabet_sum]
  simp only [aux]
  exact le_trans (le_of_eq (by ring : 0 + 1/C.V + 1/C.U + 1/C.U = 2/C.U+1/C.V)) C.test

def compressed (u d : ℕ) : Finset Word :=
  (level (u+d)).filter fun w => weight C.aux w = (1/C.U)^u*(1/C.V)^d

theorem compressed_card (u d : ℕ) :
    ((C.compressed u d).card : ℝ) ≤ C.U^u*C.V^d := by
  have hu := C.u_pos
  have hv := C.v_pos
  let x := (1/C.U)^u*(1/C.V)^d
  have hw : 0 < x := by unfold x; positivity
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = ∑ _w ∈ C.compressed u d, x := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ w ∈ C.compressed u d, weight C.aux w :=
      sum_congr rfl fun _ h => (mem_filter.mp h).2.symm
    _ ≤ ∑ w ∈ level (u+d), weight C.aux w := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => weight_nonneg C.aux_nonneg _)
    _ ≤ 1 := level_subprob C.aux_nonneg C.aux_sum _
    _ = _ := by unfold x; rw [div_pow, div_pow, one_pow, one_pow]; field_simp

theorem terminal {w : Word} {e u : ℕ} (h : S.Walk w e u) :
    1 ≤ weight S.factor w * weight C.budget w := by
  have hu := C.u_pos
  have hv := C.v_pos
  have ha := S.a_pos
  have he : weight C.budget w = C.U^u/C.V^e :=
    h.weight_formula hv.ne' rfl rfl (fun _ => rfl)
  rw [he, h.ratio]
  calc
    _ ≤ (C.U/2)^u * ((S.a : ℝ)/C.V)^e :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ ((one_le_div (by norm_num : (0:ℝ)<2)).mpr C.u_two))
        (one_le_pow₀ ((one_le_div hv).mpr C.v_le))
    _ = _ := by simp only [div_pow, one_pow]; field_simp

end Costs
end WeightedSpectrum.Four
