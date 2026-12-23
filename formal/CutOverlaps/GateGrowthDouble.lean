import CutOverlaps.GateGrowthCouple

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

variable {X Y S : Type}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (x : X → ℤ) (y : Y → ℝ) {N L m k F A u e : ℕ} {η β δ ε : ℝ}


variable (P : Measure S) [IsProbabilityMeasure P] (Z : S → Bool → Y → ℝ)
    {J : ℕ} {c : ℝ}

theorem doubling (inc : Averaged Q P Z N β c)
    (hb : 0 ≤ β) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    let h := GroupGain.rate (P.prod coin) Q (entry N Z)
    c * ((1-β)*N - h n) ≤ 2*(1+c)*(h (n+n) - h n) + 1 := by
  let r := entry N Z
  let σ := copies (P.prod coin) n
  let μ := copies Q n
  let h := GroupGain.rate (P.prod coin) Q r
  let v := fun s : Fin n → S × Bool => GroupGain.total r s
  let e := fun s => ∫ t, joined μ μ (v s) (v t) ∂σ
  let g := fun s => ∫ t, joined μ Q (v s) (r t) ∂(P.prod coin)
  let a := fun s => GroupGain.cost μ (v s)
  have combine {w h p x y u : ℝ} (b : p + h ≤ 2*x)
      (l : c*(w-p) ≤ 2*(y-u)+1) :
      c*(w+h) ≤ (2*c)*x + 2*(y-u) + 1 := by
    linarith only [mul_le_mul_of_nonneg_left b hc,l]
  have bound (s) : c * ((1-β)*N + h n) ≤ (2*c)*e s + 2*(g s-a s) + 1 :=
    combine (average_triangle μ σ μ (v s) v) (step μ Q (v s) P Z inc hb hc)
  have sum := integral_mono (μ := σ) Integrable.of_finite Integrable.of_finite bound
  have E : (∫ s, e s ∂σ) = h (n+n) := (rate_add (P.prod coin) Q r n n).symm
  have G : (∫ s, g s ∂σ) = h (n+1) := (rate_succ (P.prod coin) Q r n).symm
  have A : (∫ s, a s ∂σ) = h n := rfl
  simp only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul,E,G,A] at sum
  have mono : h (n+1) ≤ h (n+n) :=
    GroupGain.rate_mono (P.prod coin) Q r (show n+1 ≤ n+n by omega)
  change c * ((1-β)*N - h n) ≤ 2*(1+c)*(h (n+n) - h n) + 1
  linarith only [sum,mono]

end CutOverlaps.GateGrowth
