import SpectralThresholds.Cross

/-! The two conditional bounds of Section 2. No ergodicity or
independence is assumed. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

variable [IsFiniteMeasure μ] {e : α → ℂ} {b : ℕ}

def residual (e : α → ℂ) (F : Packet μ T) := energy μ T (e-F.value)

def phaseCost (F : Packet μ T) (x : α) (h : ℕ) :=
  ∑ c ∈ F.freq, ‖c^h - 1‖^2 * ‖F.part c x‖^2

lemma residual_shift (he : Coordinate μ T b e) (F : Packet μ T) (h : ℕ) :
    ∀ᵐ x ∂μ, energy μ T (shiftDiff T h e - (F.scale fun c => c^h-1).value) x ≤
      4 * residual e F x := by
  have hs := F.shifted he.preserve h
  have eq : shiftDiff T h e - (F.scale fun c => c^h-1).value =ᵐ[μ]
      shiftDiff T h (e-F.value) := by
    filter_upwards [hs] with x hx
    rw [Pi.sub_apply, ← hx]
    simp only [shiftDiff, comp_apply, Pi.sub_apply]
    ring
  filter_upwards [energy_congr T eq, shift_energy he.preserve (he.mem.sub F.mem) h]
    with x hx hy
  rw [hx]
  exact hy

theorem displacement_bound (he : Coordinate μ T b e) (F : Packet μ T) (h : ℕ) :
    ∀ᵐ x ∂μ, displacement μ T e h x ≤
      F.freq.card * ((b : ℝ)/2 * displacement μ T e h x)^2 + 4 * residual e F x := by
  let G := F.scale fun c => c^h-1
  let v := shiftDiff T h e
  have hv : MemLp v 2 μ := shift_mem he.preserve he.mem h
  filter_upwards [G.compare he.preserve hv, he.concentration h, residual_shift he F h]
    with x hx hy hz
  let d := (b : ℝ)/2 * displacement μ T e h x
  have hq := G.complete_squares x d
  have hp : 2 * (G.weight x * μ[fun y => ‖v y‖ | invariants T] x) ≤
      2 * (G.weight x * d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (G.weight_nonneg x)) (by norm_num)
  change energy μ T (v-G.value) x ≤ 4 * residual e F x at hz
  change energy μ T v x ≤ G.freq.card * d^2 + 4 * residual e F x
  linarith only [hx, hp, hq, hz]

theorem return_bound (he : Coordinate μ T b e) (F : Packet μ T) (h : ℕ) :
    ∀ᵐ x ∂μ, displacement μ T e h x ≤
      8 * residual e F x + 2 * phaseCost F x h := by
  let G := F.scale fun c => c^h-1
  let v := shiftDiff T h e
  have hv : MemLp v 2 μ := shift_mem he.preserve he.mem h
  have hh (x : α) : ‖v x‖ ≤ ‖(v-G.value) x‖ + ‖G.value x‖ := by
    rw [Pi.sub_apply]
    exact norm_le_norm_sub_add _ _
  have hq : ∀ᵐ x ∂μ, energy μ T G.value x = phaseCost F x h := by
    filter_upwards [G.orthogonal he.preserve] with x hx
    rw [hx]
    unfold G phaseCost
    simp only [Packet.scale, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  filter_upwards [energy_pair T (hv.sub G.mem) G.mem hv hh, hq, residual_shift he F h]
    with x hx hy hz
  change energy μ T (v-G.value) x ≤ 4 * residual e F x at hz
  change energy μ T v x ≤ 8 * residual e F x + 2 * phaseCost F x h
  linarith only [hx, hy, hz]

end SpectralThresholds
