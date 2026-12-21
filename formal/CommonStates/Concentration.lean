import CommonStates.Copy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The threshold under concentration of the state law

The index filter, joint laws and independent laws may all vary. A single
concentrating family realizes every fixed subcritical order. No rate
relating the small masses to one another is required.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace CommonStates

universe u v w

variable {Ω : Type u} {S : Type v} {ι : Type w}
variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

structure SharpFamily (Ω : Type u) (S : Type v) (ι : Type w)
    [MeasurableSpace Ω] [MeasurableSpace S] [Fintype S] where
  e : ι → Experiment Ω S
  d : ∀ i, Density (e i)
  pos : ∀ i s, 0 < (e i).mass s
  sharp : ∀ i, (d i).h =ᵐ[(e i).q] (e i).diagonal Finset.univ

namespace SharpFamily

variable (a : SharpFamily Ω S ι)

omit [MeasurableSingletonClass S] in
private theorem centered_term (x : ℝ) (hx : 0 < x) (u : ℝ) :
    x ^ 2 * |x⁻¹ - 1| ^ u = x ^ (2 - u) * |1 - x| ^ u := by
  rw [show x⁻¹ - 1 = (1 - x) / x by field_simp, abs_div, abs_of_pos hx,
    Real.div_rpow (abs_nonneg _) hx.le, Real.rpow_sub hx, Real.rpow_two]
  ring

omit [MeasurableSingletonClass S] in
theorem transfer (i : ι) (F : ℝ → ℝ) :
    (∫ x, F ((a.d i).h x) ∂(a.e i).q) =
      ∫ x, F ((a.e i).diagonal Finset.univ x) ∂(a.e i).q :=
  integral_congr_ae ((a.sharp i).fun_comp F)

theorem centered_formula (i : ι) (u : ℝ) :
    (∫ x, |(a.d i).h x - 1| ^ u ∂(a.e i).q) =
      1 - (∑ s : S, (a.e i).mass s ^ 2) +
        ∑ s : S, (a.e i).mass s ^ (2 - u) * |1 - (a.e i).mass s| ^ u := by
  rw [a.transfer i (fun z => |z - 1| ^ u)]
  rw [(a.e i).integral_centered_q]
  congr 1
  exact Finset.sum_congr rfl fun s _ => centered_term _ (a.pos i s) u

theorem exact_energy (i : ι) : (a.d i).energy = Fintype.card S := by
  have h2 : MemLp (a.d i).h 2 (a.e i).q :=
    ((a.e i).diagonal_memLp_two Finset.univ).ae_eq (a.sharp i).symm
  simpa only [Finset.card_univ] using
    ((a.d i).energy_eq_card_iff h2 Finset.univ (fun s _ => a.pos i s)).mpr (a.sharp i)

theorem exact_centered_two (i : ι) :
    (∫ x, |(a.d i).h x - 1| ^ 2 ∂(a.e i).q) = (Fintype.card S : ℝ) - 1 := by
  have h2 : MemLp (a.d i).h 2 (a.e i).q :=
    ((a.e i).diagonal_memLp_two Finset.univ).ae_eq (a.sharp i).symm
  have ht := a.exact_energy i
  unfold Density.energy at ht
  have hone : (∫ x, (a.d i).h x ∂(a.e i).q) = 1 := by
    simpa only [setIntegral_univ, probReal_univ] using (a.d i).represent univ MeasurableSet.univ
  simp_rw [sq_abs, sub_sq, mul_one, one_pow]
  have hi : Integrable (fun x => (a.d i).h x ^ 2 - 2 * (a.d i).h x) (a.e i).q :=
    h2.integrable_sq.sub ((a.d i).integrable.const_mul 2)
  rw [integral_add hi (integrable_const _),
    integral_sub h2.integrable_sq ((a.d i).integrable.const_mul 2), ht, integral_const_mul,
    hone, integral_const, probReal_univ, one_smul]
  ring

variable [DecidableEq S] {l : Filter ι} {s₀ : S}

/-- The state law tends pointwise to the point mass at the designated state. -/
def Concentrates (l : Filter ι) (s₀ : S) : Prop :=
  ∀ s : S, Tendsto (fun i => (a.e i).mass s) l (𝓝 (if s = s₀ then 1 else 0))

theorem subcritical (hc : a.Concentrates l s₀) {u : ℝ} (hu : 0 < u) (hu' : u < 2) :
    Tendsto (fun i => ∫ x, |(a.d i).h x - 1| ^ u ∂(a.e i).q) l (𝓝 0) := by
  have hsq : Tendsto (fun i => ∑ s : S, (a.e i).mass s ^ 2) l (𝓝 1) := by
    have hh := tendsto_finset_sum Finset.univ (fun s _ => (hc s).pow 2)
    simpa using hh
  have hterm : ∀ s : S, Tendsto (fun i =>
      (a.e i).mass s ^ (2 - u) * |1 - (a.e i).mass s| ^ u) l (𝓝 0) := by
    intro s
    have ht := ((hc s).rpow_const (.inr (sub_pos.mpr hu').le)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hc s)).abs.rpow_const (.inr hu.le))
    by_cases hs : s = s₀
    · simpa [hs, Real.zero_rpow hu.ne'] using ht
    · simpa [hs, Real.zero_rpow (sub_pos.mpr hu').ne'] using ht
  simp_rw [a.centered_formula]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq).add
    (tendsto_finset_sum Finset.univ fun s _ => hterm s)

theorem entropy (hc : a.Concentrates l s₀) :
    Tendsto (fun i => ∫ x, (a.d i).h x * Real.log ((a.d i).h x) ∂(a.e i).q) l (𝓝 0) := by
  have hterm : ∀ s : S, Tendsto (fun i =>
      (a.e i).mass s * Real.log (((a.e i).mass s)⁻¹)) l (𝓝 0) := by
    intro s
    have ht := ((Real.continuous_mul_log.tendsto _).comp (hc s)).neg
    by_cases hs : s = s₀ <;> simpa [hs, Real.log_inv, Function.comp_def] using ht
  have hsum := tendsto_finset_sum Finset.univ fun s _ => hterm s
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun i => ?_)
  exact ((a.transfer i (fun z => z * Real.log z)).trans ((a.e i).integral_log_q Finset.univ)).symm

theorem supercritical (hc : a.Concentrates l s₀) {s : S} (hs : s ≠ s₀)
    {u : ℝ} (hu : 2 < u) :
    Tendsto (fun i => ∫ x, (a.d i).h x ^ u ∂(a.e i).q) l atTop := by
  have hm : Tendsto (fun i => (a.e i).mass s) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [hs] using hc s, Eventually.of_forall fun i => a.pos i s⟩
  have hd := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hu)).comp hm
  refine tendsto_atTop_mono (fun i => ?_) hd
  rw [a.transfer i (fun z => z ^ u)]
  rw [(a.e i).integral_rpow_q Finset.univ (fun t _ => a.pos i t) (by linarith : 0 < u)]
  exact Finset.single_le_sum (fun t _ => Real.rpow_nonneg (a.pos i t).le _) (Finset.mem_univ s)

end SharpFamily

end CommonStates
