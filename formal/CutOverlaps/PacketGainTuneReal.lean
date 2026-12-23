import CutOverlaps.PacketGainTuneSchedule

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase Filter

variable {r x y T A p : ℝ} {k l v j n : ℕ} {C : Charts r}
    {I : Type*} [Fintype I]

open Pressure Pressure.Interval
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {B W V J R : ℕ} {d a : ℝ}
local notation "M" => (G.family.system.letters.card:ℝ)
local notation "S" => Scale.Support G.family.system n
local notation "T₀" => tolerance (Nat.cast ((5+R)*n:ℕ) * symbolCost G)

theorem spelling_cap (G : Generators σ) (n : ℕ) :
    (G.family.system.letters.card:ℝ)^n ≤ (2:ℝ)^((G.family.system.letters.card:ℝ)*n) := by
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_two_pow_self.le) n

theorem actual_cap (G : Generators σ) (n : ℕ) :
    (Fintype.card (Scale.Support G.family.system n):ℝ) ≤
      (2:ℝ)^((G.family.system.letters.card:ℝ)*n) :=
  (Scale.support_card _ _).trans (spelling_cap G n)

theorem Schedule.rates (q : Schedule C J d M (symbolCost G) W V B) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      let x := Defect.resolution n i
      Rates C (V*n) (depth (x/4)) (2*depth (x/8)) (2*depth (x/4))
        (tolerance (Nat.cast ((5+R)*n:ℕ) * symbolCost G) *
          mesh (Scale.Support G.family.system n) (depth (x/4))) (Scale.radius (M^n) (x/8)) := by
  filter_upwards [small_period C.pos q.positive,
    linear 4 (M+(5+R)*symbolCost G),linear ((2:ℝ)^C.steps*4*5) ((2:ℝ)^C.steps*4*V)]
    with n small first second
  intro i
  letI := Scale.support_nonempty G.family.system n
  have live : 0 < M := Nat.cast_pos.mpr G.family.system.nonempty.card_pos
  refine square_rates C small (pow_pos live _) (spelling_cap G n) (actual_cap G n)
    (mul_nonneg (Nat.cast_nonneg _) (generator_cost_nn G)) ?_ ?_ i
  · push_cast
    unfold symbolCost at first
    linarith only [first]
  push_cast
  linarith only [second]

end DistinctPressure.PacketGain.Localization
