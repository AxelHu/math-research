import CutOverlaps.HistoryOrientCouple

/-! Doubling uses an exact projection at the current
length. A lower bound at twice the length suffices. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Step.Plane
open DistinctPressure.PacketGain.Clock (Inspect light light_pair light_mass
  light_meas pay_heavy multiplier multiplier_nn split_period)
variable {X Y S : Type}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {N L m k F A u e J : ℕ} {a h η β δ ε c : ℝ}

open PlaneGain (Code pairDelta Fits)
variable (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (proj : Code) (x : X → GridPoint) (P : Measure S) [IsProbabilityMeasure P]
    (Z : S → Bool → Y → ℂ)

open PlaneGain (vectorEntry slope fitting column project projected lower tower)

private theorem combine {c w h p x y u : ℝ} (hc : 0 ≤ c)
    (a : p + h ≤ 2*x) (b : c*(w-p) ≤ 2*(y-u)+2) :
    c*(w+h) ≤ (2*c)*x + 2*(y-u) + 2 := by
  linarith only [mul_le_mul_of_nonneg_left a hc,b]

private theorem collected {c w h x y : ℝ}
    (a : c*(w+h) ≤ (2*c)*x + 2*(y-h) + 2) (b : y ≤ x) :
    c*(w-h) ≤ 2*(1+c)*(x-h)+2 := by
  linarith only [a,b]

theorem doubling (inc : Averaged Q P Z L δ c)
    (hd : 0 ≤ δ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    let t := slope (P.prod coin) Q (vectorEntry L Z)
    let d := c/2
    d * ((1-δ/2)*L - t n/2) ≤ 2*(1+d)*(t (n+n)/2 - t n/2) + 1 := by
  obtain ⟨code,keep,good⟩ := fitting L n Z
  let d := c/2
  have pd : 0 ≤ d := by positivity
  let r := column (vectorEntry L Z) code
  let σ := copies (P.prod coin) n
  let μ := copies Q n
  let h := GroupGain.rate (P.prod coin) Q r
  let v := fun s : Fin n → S × Bool => GroupGain.total r s
  let e := fun s => ∫ t, GroupGain.joined μ μ (v s) (v t) ∂σ
  let g := fun s => ∫ t, GroupGain.joined μ Q (v s) (r t) ∂(P.prod coin)
  let a := fun s => GroupGain.cost μ (v s)
  have bound (s) : d * ((2-δ)*L + h n) ≤ (2*d)*e s + 2*(g s-a s) + 2 := by
    refine combine pd (average_triangle μ σ μ (v s) v) ?_
    dsimp only [g,a,v,r]
    rw [project]
    exact step μ Q code (tower (vectorEntry L Z) s) P Z inc hd hc (good s)
  have sum := integral_mono (μ := σ) Integrable.of_finite Integrable.of_finite bound
  have E : (∫ s, e s ∂σ) = h (n+n) := (rate_add (P.prod coin) Q r n n).symm
  have G : (∫ s, g s ∂σ) = h (n+1) := (rate_succ (P.prod coin) Q r n).symm
  have A : (∫ s, a s ∂σ) = h n := rfl
  simp only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul,E,G,A] at sum
  have step := collected sum (rate_mono (P.prod coin) Q r (show n+1 ≤ n+n by omega))
  let t := slope (P.prod coin) Q (vectorEntry L Z)
  have eq : h n = t n := projected code (P.prod coin) Q _ keep
  have le : h (n+n) ≤ t (n+n) := lower code (P.prod coin) Q _ _
  rw [eq] at step
  change d * ((1-δ/2)*L - t n/2) ≤ 2*(1+d)*(t (n+n)/2 - t n/2) + 1
  linarith only [step,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1+d)]

end CutOverlaps.History.Oriented
