import CutOverlaps.HistoryGateGain

/-! All small-gate conclusions on the actual record. The public index
alphabet depends only on the fixed numbers M and J. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Components Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}


open Probe Angles

structure Small {Γ X : Type} [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (γ : Measure Γ) (U : Γ → Piece G) (idx : Γ → X) (label : Cells Γ)
    (N : ℕ) (W C a η : ℝ) : Prop where
  low : ∀ i, W ≤ (U i).cost
  high : ∀ i, (U i).cost ≤ W+C
  price : a*W ≤ entropy γ univ (Dictionary.label id) (Dictionary.label idx)
  apart : Cylinder.DisjointClass U idx
  thin : ∀ i j, j ∈ label.atPoint i → ∀ y, dist ((U i).act y) ((U j).act y) ≤ period N
  rich : ∀ y : unitInterval,
    (1-η)*N ≤ entropy γ univ (scalar N (fun i => radial (deriv (U i).wordFun y))) label

variable {δ ε η : ℝ} {N L₀ : ℕ} [NeZero J]
    (p : Sep D a) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (L : Bool → Piece G) (T : Fin J → Piece G)

local notation "S" => p.restart n (2*L₀)

theorem small (r : Profile.Ready p hol δ J) (err : 0 ≤ ε)
    (size : ∀ s, Tail.charge D (link L T s) ≤ b)
    (active : 0 < M) (long : J ≤ L₀*n)
    (accurate : Precise D M (L₀*n)) (gain : Gain L T M (L₀*n) δ ε η) :
    Small (law S M J) (word S (link L T) M) (idx S M J) (seen S M J)
      (L₀*n) ((6*M*L₀:ℕ)*n:ℝ) (overhead p L₀ M b) a η := by
  have packet := restarted L T p r.rate size n L₀ M
  have deep (i : (S).A) : ((2*(L₀*n):ℕ):ℝ) ≤ ((S).piece i).cost := by
    rw [← Nat.mul_assoc,Nat.cast_mul]
    exact (p.restart_cost n (2*L₀) i).1
  refine ⟨packet.low,fun u => (cost_le_charge D _).trans (packet.high u),
    conditional p r.rate n L₀ M,disjoint _ _ M (p.restart_disjoint n (2*L₀)),?_,?_⟩
  · have ok (i : (S).A) : ((L₀*n:ℕ):ℝ) ≤ ((S).piece i).cost :=
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans (deep i)
    exact fun i j eq y => close S _ M active ok i j eq y y
  intro y
  have enough : L₀*n+J ≤ 2*L₀*n := by rw [Nat.mul_assoc,two_mul]; omega
  have low := gain (S).ν (S).ν (S).ν (S).piece (S).piece (S).piece (fun z => by
    rw [Profile.small p hol r enough z]
    positivity)
  exact le_of_add_le_add_right (low.trans (actual S L T accurate deep y))

end CutOverlaps.History.Gate
