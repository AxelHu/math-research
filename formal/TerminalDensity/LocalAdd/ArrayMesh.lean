import TerminalDensity.LocalAdd.ArrayBase

/-! Charge finite costs to the corresponding half-open cells, including translated
reflections. Each cell has mass exactly its coefficient divided by the mesh size. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd.ArrayTransfer

variable {N : ℕ} {s : Finset ℕ} {idx : ℕ → ℕ} {v : ℕ → ℝ}

def tile (N i : ℕ) : Set ℝ := Ico ((i : ℝ)/N) (((i : ℝ)+1)/N)

def charge (N : ℕ) (s : Finset ℕ) (idx : ℕ → ℕ) (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, (tile N (idx k)).indicator (fun _ => v k) x

theorem tile_mem (hn : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ tile N ⌊(N : ℝ)*x⌋₊ := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  simp only [tile, mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn', mul_comm x (N : ℝ)]
  exact ⟨Nat.floor_le (mul_nonneg hn'.le hx), Nat.lt_floor_add_one _⟩

theorem index_lt (hn : 0 < N) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ⌊(N : ℝ)*x⌋₊ < N := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  rw [Nat.floor_lt (mul_nonneg hn'.le hx.1)]
  exact mul_lt_of_lt_one_right hn' hx.2

private theorem tile_int (N i : ℕ) (a : ℝ) :
    Integrable ((tile N i).indicator (fun _ => a)) := by
  apply (integrable_indicator_iff measurableSet_Ico).mpr
  exact integrableOn_const (measure_Ico_lt_top.ne)

theorem charge_int (N : ℕ) (s : Finset ℕ) (idx : ℕ → ℕ) (v : ℕ → ℝ) :
    Integrable (charge N s idx v) :=
  integrable_finset_sum s (fun k _ => tile_int N (idx k) (v k))

theorem charge_sum (hn : 0 < N) (s : Finset ℕ) (idx : ℕ → ℕ) (v : ℕ → ℝ) :
    (∫ x, charge N s idx v x) = (∑ k ∈ s, v k) / (N : ℝ) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  unfold charge
  rw [integral_finset_sum s (fun k _ => tile_int N (idx k) (v k)), Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tile
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    ← sub_div, add_sub_cancel_left, max_eq_left (by positivity), smul_eq_mul]
  ring

theorem charge_nn (N : ℕ) (s : Finset ℕ) (idx : ℕ → ℕ) (hv : ∀ k, 0 ≤ v k) (x : ℝ) :
    0 ≤ charge N s idx v x :=
  Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => hv k) x

theorem single_charge (hn : 0 < N) (hv : ∀ k, 0 ≤ v k) {k : ℕ}
    (hk : k ∈ s) {x : ℝ} (hx : 0 ≤ x) (hi : idx k = ⌊(N : ℝ)*x⌋₊) :
    v k ≤ charge N s idx v x := by
  have ht : x ∈ tile N (idx k) := hi.symm ▸ tile_mem hn hx
  have h := Finset.single_le_sum
    (f := fun j => (tile N (idx j)).indicator (fun _ => v j) x)
    (fun j _ => indicator_nonneg (fun _ _ => hv j) x) hk
  simpa only [charge, indicator_of_mem ht] using h

/-- We integrate the actual function on a partial row and a nonnegative
majorant on the full line. The grid cut at the right endpoint is exact. -/
theorem row_mono {F G : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : IntegrableOn F (Ico 0 b)) (hg : Integrable G) (hn : ∀ x, 0 ≤ G x)
    (h : ∀ x ∈ Ico 0 b, F x ≤ G x) :
    (∫ x in (0 : ℝ)..b, F x) ≤ ∫ x, G x := by
  rw [intervalIntegral.integral_of_le hb, ← integral_Ico_eq_integral_Ioc]
  exact (setIntegral_mono_on hf hg.integrableOn measurableSet_Ico h).trans
    (setIntegral_le_integral hg (ae_of_all _ hn))

end TerminalDensity.LocalAdd.ArrayTransfer
