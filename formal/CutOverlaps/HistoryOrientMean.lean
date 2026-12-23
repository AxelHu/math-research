import CutOverlaps.HistoryOrientCharge

/-! Average the fresh environment only after the two
directions have been charged on their common parent grid. -/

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

variable (w : S → Y → ℂ) (Z₀ : (S × Bool) → Bool → Y → ℂ)

def revenue (N : ℕ) :=
  (∫ s, joined μ Q (proj ∘ x) (fun t => proj (planeBin N (pairDelta Z s t))) ∂P) -
    GroupGain.cost μ (proj ∘ x)

def Averaged (N : ℕ) (β c : ℝ) :=
  ∀ {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (μ : Measure X) [IsProbabilityMeasure μ] (proj : Code) (x : X → GridPoint),
    (∀ s, Fits proj x N (pairDelta Z s)) →
    GroupGain.cost μ x ≤ (2-β)*N → c*N ≤ revenue μ Q proj x P Z N

def vectors (s : S) (b : Bool) := pairDelta Z₀ (s,b)

def average (N m k : ℕ) :=
  ∫ s, payment μ Q (w s.1) proj x (pairDelta Z₀ s) N m k ∂(P.prod coin)

theorem mean_pay (N k : ℕ) {E : Finset ℕ} (sub : E ⊆ Finset.range N) :
    (∑ m ∈ E, average μ Q proj x P w Z₀ N m k) ≤
      k * revenue μ Q proj x (P.prod coin) Z₀ N := by
  have h (s : S × Bool) :
      (∑ m ∈ E, payment μ Q (w s.1) proj x (pairDelta Z₀ s) N m k) ≤
        k * (joined μ Q (proj ∘ x) (fun t => proj (planeBin N (pairDelta Z₀ s t))) -
          GroupGain.cost μ (proj ∘ x)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => payment_nn _ _ _ _ _ _ _ _ _)).trans (payments _ _ _ _ _ _ _ _)
  have a := integral_mono (μ := P.prod coin) Integrable.of_finite Integrable.of_finite h
  rw [integral_finset_sum _ (fun i _ => Integrable.of_finite),integral_const_mul,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
    one_smul] at a
  exact a

def increment (m F : ℕ) (s : S) := level Q (w s) (m+F) - level Q (w s) m

theorem mean_charge (M : Choice a h η F)
    (geom : ∀ s, Frame (w s) (vectors Z₀ s) a h)
    (pa : 0 < a) (ph : 0 < h) (pe : 0 < η)
    (fit : Ready M A e) (le : u ≤ N) (depth : M.K ≤ N-u)
    (signal : η ≤ contrast μ x (2^(N-u)))
    (kept : ∀ s, Fits proj x N (pairDelta Z₀ s)) (large : 5 ≤ δ/4*F)
    (inc : δ/2*F ≤ ∫ s, increment Q w (u+A) F s ∂P) :
    δ/4*F ≤ 2 * multiplier 2 F M.gain * average μ Q proj x P w Z₀ N (u+A) (F+e) := by
  let f (s : S × Bool) := payment μ Q (w s.1) proj x (pairDelta Z₀ s) N (u+A) (F+e)
  have step (s : S) : increment Q w (u+A) F s ≤
      5 + 2 * multiplier 2 F M.gain * (∫ b, f (s,b) ∂coin) := by
    rw [coin_mean]
    refine (charged μ Q _ proj x _ M (geom s) pa ph pe fit le depth signal
      (fun b => kept (s,b))).trans_eq ?_
    dsimp only [vectors,f]
    ring
  have r := inc.trans (integral_mono Integrable.of_finite Integrable.of_finite step)
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul] at r
  change _ ≤ _ * (∫ s, f s ∂(P.prod coin))
  rw [integral_prod _ Integrable.of_finite]
  linarith only [large,r]

end CutOverlaps.History.Oriented
