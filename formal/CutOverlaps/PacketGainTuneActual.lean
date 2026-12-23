import CutOverlaps.PacketGainTunePoint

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


variable {i : ℕ}
local notation "CUT" => (Defect.resolution n i)
local notation "LIM" => (depth (CUT/4))
local notation "GOAL" => (Scale.radius (M^n) (CUT/8))
local notation "GUESS" => candidate δ marks L H

def Located (n i R : ℕ) : Prop :=
  ∃ bad : Set OUT, (PUBLAW).real bad ≤ 1/(Fintype.card (Scale.Support G.family.system n):ℝ) ∧
    ∀ e ∉ bad, ∀ y z : Scale.Support G.family.system n,
      Pair ((Piece.mk n y).join δ) ((Piece.mk n z).join δ) (link δ marks L H e)
        (depth (Defect.resolution n i/4))
        (tolerance (Nat.cast ((5+R)*n:ℕ) * symbolCost G) *
          mesh (Scale.Support G.family.system n) (depth (Defect.resolution n i/4)))
        (Scale.radius (M^n) (Defect.resolution n i/8))

set_option maxHeartbeats 550000 in
theorem Schedule.located (E : Extend G r) (q : Schedule C J d M (symbolCost G) W V B)
    (hn : 0 < n) (hi : i ≤ J) (ha : d ≤ a)
    (cut : δ.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (bridge : ∀ i, (L i).length ≤ n)
    (bound : ∀ y, B*(n:ℝ) ≤ (H y).cost)
    (power : ∀ x, ρ.real {y | ((H y).act 0:ℝ) ∈ Icc x (x+period (W*n))} ≤
      (2:ℝ)^(-a*(↑(W*n:ℕ):ℝ)+2*n))
    (rates : Rates C (V*n) LIM (2*depth (CUT/8)) (2*LIM)
      (T₀ * mesh S LIM) GOAL) :
    Located (t := t) (j := j) ξ δ marks L ρ H n i R := by
  letI := Scale.support_nonempty G.family.system n
  have ball := q.point (t := t) (j := j) ξ δ marks L ρ H hn cut fixed bridge power
  have short (e : OUT) := q.short hn hi (link_long δ marks L H e bound)
  let U (u : S) := (Piece.mk n u).join δ
  obtain ⟨bad,rare,all⟩ := sample E rates U (link δ marks L H) short (by positivity) ball
  exact ⟨bad,rare.trans (q.mass hn hi ha (actual_cap G n)),all⟩

end DistinctPressure.PacketGain.Localization
