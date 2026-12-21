import TerminalDensity.LocalAdd.Endpoint

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

/-- Mass of all complete cells before the point x. -/
def complete (N : ℕ) (α : ℕ → ℝ) (x : ℝ) :=
  (∑ j ∈ Finset.range ⌊(N : ℝ)*x⌋₊, α j) / (N : ℝ)

theorem prefix_minorant {N : ℕ} (hN : 0 < N) {v : ℝ} (hv : 0 ≤ v)
    {α : ℕ → ℝ} {F : ℝ → ℝ} (hf : IntervalIntegrable F volume 0 v)
    (hn : ∀ x, 0 ≤ F x) (hu : ∀ x, arrayActive N α x ≤ F x) :
    complete N α v ≤ prim F v := by
  let m := ⌊(N : ℝ)*v⌋₊
  let G := ArrayTransfer.charge N (Finset.range m) id α
  have hm : (m : ℝ) ≤ N*v := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hv)
  have hx : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht {x : ℝ} {j : ℕ} (h : x ∈ ArrayTransfer.tile N j) :
      (j : ℝ) ≤ N*x ∧ (N : ℝ)*x < j+1 := by
    rw [ArrayTransfer.tile,mem_Ico,div_le_iff₀ hx,lt_div_iff₀ hx,mul_comm] at h
    exact h
  have hz : ∀ x ∉ Ico 0 v, G x = 0 := by
    intro x hx'
    refine Finset.sum_eq_zero fun i hi => indicator_of_notMem ?_ _
    intro h
    have h₁ := ht (j := i) h
    have h₂ : (i : ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact hx' ⟨nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h₁.1) hx,
      lt_of_mul_lt_mul_left (h₁.2.trans_le (h₂.trans hm)) hx.le⟩
  have hb : ∀ x ∈ Ico 0 v, G x ≤ F x := by
    intro x hx'
    by_cases h : ⌊(N : ℝ)*x⌋₊ ∈ Finset.range m
    · unfold G ArrayTransfer.charge
      rw [Finset.sum_eq_single_of_mem _ h]
      · rw [id_eq,indicator_of_mem (ArrayTransfer.tile_mem hN hx'.1)]
        exact hu x
      intro j _ hj
      refine indicator_of_notMem ?_ _
      exact fun h => hj (Nat.floor_eq_iff (mul_nonneg hx.le hx'.1) |>.mpr (ht (j := j) h)).symm
    have hz' : G x = 0 := by
      refine Finset.sum_eq_zero fun j hj => indicator_of_notMem ?_ _
      intro he
      exact h ((Nat.floor_eq_iff (mul_nonneg hx.le hx'.1) |>.mpr (ht (j := j) he)).symm ▸ hj)
    rw [hz']
    exact hn x
  have hG : Integrable G := ArrayTransfer.charge_int _ _ _ _
  rw [complete,← ArrayTransfer.charge_sum hN _ id,prim,intervalIntegral.integral_of_le hv,
    ← integral_Ico_eq_integral_Ioc]
  simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero hz] using
    setIntegral_mono_on hG.integrableOn
      ((intervalIntegrable_iff_integrableOn_Ico_of_le hv).mp hf) measurableSet_Ico hb

namespace Samples
variable (s : Samples)

/-- Lower bounds are placed on the original angular entries, with
an error tending to zero at each fixed prefix. -/
def Prefix (b q : ℝ) : Prop :=
  ∀ v ∈ Icc 0 b, ∀ r < q*v, ∀ᶠ n in atTop, r ≤ complete (s.N n) (s.α n) v

theorem value_major (n k : ℕ) (hn : 0 < s.N n) {v : ℝ} (hv : 0 ≤ v) :
    complete (s.N n) (s.α n) v ≤ cum s.p (fun i => s.pre i k n) v + cut k * v := by
  have ha (i : ℕ) : Profile (s.pre i k n) := arrayIn_profile _ _ _ _
  have hi := rate_integrable ha s.p 0 v
  have hnn : ∀ x, 0 ≤ rate s.p (fun i => s.pre i k n) x + cut k :=
    fun x => add_nonneg (Finset.sum_nonneg fun i _ => (ha i).nn x) (cut_pos k).le
  have hb := prefix_minorant hn hv (hi.add intervalIntegrable_const) hnn
    (fun x => s.pre_sum n k x)
  rw [prim, intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    ← cum_diff ha s.p 0 v,cum_zero,sub_zero,mul_comm v] at hb
  exact hb

end Samples

end TerminalDensity.LocalAdd
