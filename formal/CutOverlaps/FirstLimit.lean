import CutOverlaps.FirstSchedule

/-! The limit in the word length is taken with the endpoint
budget fixed. Only the target sequence must stay fixed as the
budget decreases. All other constants and errors may vary. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.First
open Grid

def Estimate (v : ℕ → ℝ) (m : ℕ) (S η : ℝ) : Prop :=
  ∃ (C : ℝ) (err u : ℕ → ℝ), Tendsto err atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,
      v n ≤ (S+err n)*(n:ℝ) + 1 + C*(1+(n:ℝ)*u n) +
        (2*η+(1/4:ℝ)^n) * ((n:ℝ)*symbolBits m)

def excess (v : ℕ → ℝ) (S : ℝ) (n : ℕ) := max 0 (v n / (n:ℝ) - S)

variable {v : ℕ → ℝ} {m : ℕ} {S η : ℝ}

theorem Estimate.upper (h : Estimate v m S η) {δ : ℝ}
    (small : 2*η*symbolBits m < δ) :
    ∀ᶠ n in atTop, v n / (n:ℝ) - S < δ := by
  obtain ⟨C,err,u,e,d,bound⟩ := h
  have nz : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have tail : Tendsto (fun n : ℕ => (1/4:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim := ((e.add nz).add ((nz.add d).const_mul C)).add
    ((tail.const_add (2*η)).mul_const (symbolBits m))
  simp only [zero_add,mul_zero,add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds small),bound,eventually_ge_atTop 1]
    with n lt le one
  refine lt_of_le_of_lt ?_ lt
  have hp : (0:ℝ) < n := by exact_mod_cast one
  change _ ≤ err n + (n:ℝ)⁻¹ + C*((n:ℝ)⁻¹ + u n) + (2*η+(1/4:ℝ)^n)*symbolBits m
  field_simp
  linarith only [le]

theorem vanishing (all : ∀ᶠ η : ℝ in 𝓝[>] 0, Estimate v m S η) :
    Tendsto (excess v S) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro t lt
    exact Eventually.of_forall fun n => lt.trans_le (le_max_left _ _)
  intro δ pos
  have continuous : ContinuousAt (fun t => 2*t*symbolBits m) (0:ℝ) := by fun_prop
  have lim := continuous.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨η,h,lt⟩ := (all.and (lim.eventually
    (gt_mem_nhds (by simpa using pos : 2*0*symbolBits m < δ)))).exists
  exact (h.upper lt).mono fun _ h => max_lt pos h

theorem excess_bound (v : ℕ → ℝ) (S : ℝ) {n : ℕ} (hn : 0 < n) :
    v n ≤ (S+excess v S n)*(n:ℝ) := by
  have b : v n / (n:ℝ) - S ≤ excess v S n := le_max_right _ _
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp (by linarith only [b])

end CutOverlaps.First
