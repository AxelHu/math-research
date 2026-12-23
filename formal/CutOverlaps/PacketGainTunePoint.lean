import CutOverlaps.PacketGainTuneReal
import CutOverlaps.PacketGainMapsPacket
import CutOverlaps.HistoryTailPower

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase Filter

variable {r x y T A p : ℝ} {k l v n : ℕ} {C : Charts r}

open Pressure Pressure.Interval
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {B W V J R : ℕ} {d a : ℝ}
local notation "M" => (G.family.system.letters.card:ℝ)
local notation "S" => Scale.Support G.family.system n
local notation "T₀" => tolerance (Nat.cast ((5+R)*n:ℕ) * symbolCost G)

open History.Cylinder History.Tail Stage
variable {s t j : ℕ} [NeZero s] {I Y : Type}
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (δ : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G)
variable (ρ : Measure Y) [IsProbabilityMeasure ρ] (H : Y → Piece G)
local notation "OUT" => Shown s t j I Y
local notation "PUBLAW" => Measure.prod (coin s)
  (Measure.prod (coin s) (Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) ρ))

omit [NeZero s] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] in
theorem link_long (e : Shown s t j I Y)
    (bound : ∀ y, B*(n:ℝ) ≤ (H y).cost) :
    B*(n:ℝ) ≤ (link δ marks L H e).cost := by
  have step (u w : Piece G) : w.cost ≤ (u.join w).cost :=
    (le_add_of_nonneg_left (cost_nn u)).trans (u.cost_lower w)
  exact (bound _).trans ((step _ _).trans ((step _ _).trans (step _ _)))

set_option maxHeartbeats 450000 in
theorem Schedule.point (q : Schedule C J d M (symbolCost G) W V B)
    (hn : 0 < n) (cut : δ.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (bridge : ∀ i, (L i).length ≤ n)
    (power : ∀ x, ρ.real {y | ((H y).act 0:ℝ) ∈ Icc x (x+period (W*n))} ≤ p) :
    SmallBall (PUBLAW) (fun e => (link δ marks L H e).act 0) (period (V*n)) p := by
  apply SmallBall.prod (μ := coin s) (ν :=
    (coin s).prod (((Clock.dialLaw t j).prod ξ).prod ρ))
  intro i
  apply SmallBall.prod (μ := coin s) (ν := ((Clock.dialLaw t j).prod ξ).prod ρ)
  intro u
  apply SmallBall.prod (μ := (Clock.dialLaw t j).prod ξ) (ν := ρ)
  intro z
  let F := (L z.2).join (δ.join (marks u))
  have len : F.length ≤ 3*n := by
    change (L z.2).length + (δ.length + (marks u).length) ≤ 3*n
    linarith only [cut,bridge z.2,fixed u]
  have loss : Charge F.act (3*n*symbolCost G) := by
    apply (raw_charge F.value.property).weaken
    apply mul_le_mul_of_nonneg_right _ (generator_cost_nn G)
    exact_mod_cast len
  change SmallBall ρ (F.act ∘ fun y => (H y).act 0) (period (V*n)) p
  exact SmallBall.after (P := fun y => (H y).act 0) power loss (q.margin hn)

end DistinctPressure.PacketGain.Localization
