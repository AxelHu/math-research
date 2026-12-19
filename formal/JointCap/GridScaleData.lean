import JointCap.GridScale
import JointCap.GridAssignments
import JointCap.PeakGaps

/-! Canonical stopping data. The family, the labels and both costs are
chosen only once and work simultaneously at all orders. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {b : ℝ → Family V} {a : Family V} {K : Set (V →L[ℝ] Y)}
  {R H J C q : ℝ} {X : Set V}

def stoppedLabel (b : ℝ → Family V) (n : ℝ) (P : V →L[ℝ] Y) :=
  centerCube (b n) P (targetChart Y) (cubeSide (Module.finrank ℝ Y)) n 0

def stoppedEntropy (b : ℝ → Family V) (q n : ℝ) (P : V →L[ℝ] Y) : ℝ :=
  gridRenyi (b n) (stoppedLabel b n P) q

def stoppedMinEntropy (b : ℝ → Family V) (n : ℝ) (P : V →L[ℝ] Y) : ℝ :=
  lawMinEntropy (gridMass (b n) (stoppedLabel b n P))

def rootScore (b : ℝ → Family V) (R q n : ℝ) (P : V →L[ℝ] Y) : ℝ :=
  sSup (gridRoots (b n) P R n q)

def peakRootScore (b : ℝ → Family V) (R n : ℝ) (P : V →L[ℝ] Y) : ℝ :=
  sSup (gridPeakRoots (b n) P R n)

variable [MeasurableSpace V] [MeasurableSpace Y] {μ : Measure V}

structure StoppedGrids (a : Family V) (μ : Measure V) (K : Set (V →L[ℝ] Y))
    (R H J C : ℝ) (b : ℝ → Family V) : Prop where
  time : 0 ≤ H
  duration : ∀ i, a.duration i ≤ H
  first : ∀ n ≥ (1 : ℝ), Family.First a n (b n)
  costs : ∀ n ≥ (1 : ℝ), ∀ P ∈ K, GridWindows (b n) P R n (n + H) (stoppedLabel b n P) J ∧
    EntropyGap (cellProbability (μ.map P) (imageGrid Y n))
      (gridMass (b n) (stoppedLabel b n P)) C

theorem StoppedGrids.finite (s : StoppedGrids a μ K R H J C b)
    (hp : ∀ i, 0 < a.p i) (hq : 0 ≤ q) :
    ScaleWindow K (fun P => projectedGridEntropy μ P q) (stoppedEntropy b q)
      (rootScore b R q) H (log J) C := by
  refine ⟨s.time, ?_⟩
  intro n hn P hP
  obtain ⟨hw, he⟩ := s.costs n hn P hP
  have hg := he.finite q hq
  rw [grid_lawRenyi ((s.first n hn).pos hp)] at hg
  exact ⟨hg, hw.finite q hq⟩

theorem StoppedGrids.peak (s : StoppedGrids a μ K R H J C b)
    (hp : ∀ i, 0 < a.p i) :
    ScaleWindow K (projectedMinEntropy μ) (stoppedMinEntropy b) (peakRootScore b R)
      H (log J) C := by
  refine ⟨s.time, ?_⟩
  intro n hn P hP
  obtain ⟨hw, he⟩ := s.costs n hn P hP
  obtain ⟨j, hj, hg⟩ := hw.peak
  refine ⟨he.peak, ?_⟩
  unfold clippedScore stoppedMinEntropy
  rw [grid_lawMinEntropy ((s.first n hn).pos hp) hj]
  exact hg

theorem stoppedGrids_exist [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ]
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ R H J C : ℝ, ∃ b : ℝ → Family V, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧
      IsGreatest (Set.range a.duration) H ∧ 0 < J ∧ StoppedGrids a μ K R H J C b := by
  obtain ⟨R, H, M, hR, hx, hH, _, hs⟩ := normed_grid_comparison ha hp ht hK hne hX hμ
  let d := Module.finrank ℝ Y
  let L := targetChart Y
  let c := cubeSide d
  let J := chartBudget L c R M
  let C := log (cubeNeighborCount (Fintype.card (Fin d)) c (‖L‖ * M * R))
  letI : Nonempty (Family V) := ⟨a⟩
  unfold ChartComparison at hs
  choose! b hb hc using hs
  obtain ⟨P, hP⟩ := hne
  obtain ⟨j, hj⟩ := hH.1
  refine ⟨R, H, J, C, b, hR, hx, hH, (hc 1 zero_lt_one P hP 0).1.pos,
    (ht j).le.trans_eq hj, fun i => hH.2 ⟨i, rfl⟩, ?_, ?_⟩
  · exact fun n hn => hb n (zero_lt_one.trans_le hn)
  · exact fun n hn Q hQ => hc n (zero_lt_one.trans_le hn) Q hQ 0

end JointCap
