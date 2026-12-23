import CutOverlaps.PacketGainTuneActual

/-! A single restart length works for every admissible
separated alphabet and all the prescribed windows. The
alphabet, entropy and analytic precision may be fixed later. -/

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
variable {s t j : ℕ} [NeZero s] {I : Type}
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (δ : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G)

variable {D : Distortion.Data G.map Line.segment}

def Ready (G : Generators σ) (J : ℕ) (d : ℝ) (B : ℕ) :=
  ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (D : Distortion.Data G.map Line.segment) (a : ℝ) (p : Sep D a), d ≤ a → a ≤ 1 →
    toll D + B*(p.extra+toll D) < n →
    ∀ (s t j : ℕ) [NeZero s] (I : Type) [MeasurableSpace I] [MeasurableSingletonClass I]
      [Fintype I] (ξ : Measure I) [IsProbabilityMeasure ξ] (δ : Piece G)
      (marks : Fin s → Piece G) (L : I → Piece G),
      δ.length ≤ n → (∀ i, (marks i).length ≤ n) → (∀ i, (L i).length ≤ n) →
      ∀ i ≤ J, Located (t := t) (j := j) ξ δ marks L
        (p.restart n B).ν (p.restart n B).piece n i R

set_option maxHeartbeats 650000 in
theorem ready (an : ∀ i, AnalyticOnNhd ℝ (G.map i) Line.segment)
    (J : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, 0 < B ∧ Ready G J d B := by
  obtain ⟨r,E⟩ := extend an
  obtain ⟨E⟩ := E
  obtain ⟨C⟩ := charts E.pos
  obtain ⟨W,V,B,q⟩ := schedule C J hd M (symbolCost G)
  refine ⟨B,q.positive.trans_le ((Nat.le_add_right _ _).trans q.long),?_⟩
  intro R
  filter_upwards [q.rates R,eventually_gt_atTop 0] with n rates hn
  intro D a p ha small room s t j _ I _ _ _ μ _ δ marks L cut fixed bridge i hi
  have high := Nat.mul_le_mul_right n q.sampled
  have power := p.power B (hd.le.trans ha) small hn room high (fun _ => 0)
  exact q.located μ δ marks L (p.restart n B).ν (p.restart n B).piece
    E hn hi ha cut fixed bridge (fun y => (p.restart_cost n B y).1)
    power (rates i)

end DistinctPressure.PacketGain.Localization
