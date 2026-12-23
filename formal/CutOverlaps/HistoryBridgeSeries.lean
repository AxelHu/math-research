import CutOverlaps.HistoryBridgeAffine
import CutOverlaps.HistoryJetTaylor

/-! Coefficients always denote increments from the identity.
The high-degree estimate keeps its precise power of the signed
anchor multiplier. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}

def coeff (H : ℝ → ℝ) (q : ℝ) (D : ℕ) (j : Fin (D+1)) : ℝ :=
  (iteratedDeriv j H 0 / j.val.factorial) * q^j.val / q - if j.val = 1 then 1 else 0

def poly (z : Fin (D+1) → ℝ) (x : ℝ) := x + ∑ j, z j * x ^ j.val

theorem evaluate (hd : 0 < D) (H : ℝ → ℝ) (q x : ℝ) :
    poly (coeff H q D) x = taylor H 0 D (q*x) / q := by
  let i : Fin (D+1) := ⟨1,Nat.succ_lt_succ hd⟩
  have single : (∑ j : Fin (D+1), (if j.val = 1 then (1:ℝ) else 0) * x^j.val) = x := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [i]
    intro j _ h
    rw [if_neg (show j.val ≠ 1 from fun eq => h (Fin.ext eq)),zero_mul]
  simp only [poly,coeff,sub_mul,Finset.sum_sub_distrib,single,add_sub_cancel,taylor,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_zero,mul_pow]
  ring

theorem high (sol : Solution F G H r R M D) (pr : 0 < r)
    (pos : 0 < |q|) (unit : |q| ≤ 1)
    (hd : 0 < d) (j : Fin (D+1)) (hj : d < j.val) :
    |coeff H q D j| ≤ M * |q|^d := by
  rw [coeff,if_neg (show j.val ≠ 1 by omega),sub_zero,abs_div,abs_mul,abs_pow,
    div_le_iff₀ pos,mul_assoc,←pow_succ]
  have bd := sol.bd 0 (center pr) j.val (hd.trans hj) j.isLt.le
  have le : |iteratedDeriv j H 0 / j.val.factorial| ≤ M := by
    rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ j.val.factorial from Nat.cast_nonneg _)]
    exact (div_le_self (abs_nonneg _)
      (by exact_mod_cast Nat.factorial_pos j.val)).trans bd
  exact mul_le_mul le (pow_le_pow_of_le_one pos.le unit hj)
    (pow_nonneg pos.le _) ((abs_nonneg _).trans bd)

theorem coefficients (hd : 0 < D) (sol : Solution F G H r R M D) (pr : 0 < r)
    (pos : 0 < |q|) (unit : |q| ≤ 1) (big : 1 ≤ L)
    (room : |q| * L ≤ r) (nn : 0 ≤ δ) (tiny : M * (|q| * L) ≤ δ)
    (hu : Input u L) (tag : Tag u v δ) (fit : Fits H q u v δ) :
    ‖coeff H q D‖ ≤ 8*L*δ := by
  have l : 0 < L := zero_lt_one.trans_le big
  obtain ⟨a,b⟩ := affine hd sol pos hu big room nn tiny tag fit
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro j
  rw [Real.norm_eq_abs]
  by_cases zero : j.val = 0
  · simpa [coeff,zero] using a
  by_cases one : j.val = 1
  · have le := b.trans (mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ 8*L by linarith) nn)
    simpa [coeff,one,abs_pos.mp pos] using le
  have e := high sol pr pos unit (show 0 < 1 by decide) j (by omega)
  rw [pow_one] at e
  have le : M * |q| ≤ δ := (le_mul_of_one_le_right ((abs_nonneg _).trans e) big).trans
    ((mul_assoc _ _ _).trans_le tiny)
  exact e.trans (le.trans (le_mul_of_one_le_left nn (by linarith)))

end CutOverlaps.History.Scaled
