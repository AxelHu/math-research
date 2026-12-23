import CutOverlaps.HistoryOrientAverage

/-! Couple the two selector choices on one copy of the
fresh law, retaining only the average over environments. -/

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

open PlaneGain (vectorEntry column)

theorem affine (inc : Averaged Q P Z N β c) (hb : 0 ≤ β) (hc : 0 ≤ c)
    (good : ∀ s, Fits proj x N (pairDelta Z s)) :
    c/2 * ((2-β)*N - GroupGain.cost μ (proj ∘ x)) ≤ revenue μ Q proj x P Z N := by
  obtain ⟨s,_⟩ := nonempty_of_measure_ne_zero
    (show P (Set.univ : Set S) ≠ 0 by simp)
  have eq : GroupGain.cost μ (proj ∘ x) = GroupGain.cost μ x :=
    PlaneGain.cost_eq μ proj x (good s).1
  by_cases low : GroupGain.cost μ x ≤ (2-β)*N
  · rw [eq]
    have h : (2-β)*N - GroupGain.cost μ x ≤ 2*N := by
      linarith only [cost_nonneg μ x,mul_nonneg hb (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c/2)).trans
      ((show c/2*(2*N) = c*N by ring).le.trans (inc μ proj x good low))
  have h := integral_mono (μ := P) (integrable_const (GroupGain.cost μ (proj ∘ x)))
    Integrable.of_finite (fun s => joined_ge μ Q (proj ∘ x)
      (fun t => proj (planeBin N (pairDelta Z s t))))
  rw [integral_const,probReal_univ,one_smul] at h
  refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ c/2) ?_)
    (sub_nonneg.mpr h)
  rw [eq]
  exact sub_nonpos.mpr (le_of_not_ge low)

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
theorem pair (s : S) (N : ℕ) :
    let u := proj ∘ x
    let r := column (vectorEntry N Z) proj
    joined (μ.prod μ) Q (gap u u) (fun t => proj (planeBin N (pairDelta Z s t))) -
        GroupGain.cost (μ.prod μ) (gap u u) ≤
      2 * ((∫ i, joined μ Q u (r (s,i)) ∂coin) - GroupGain.cost μ u) + 2 := by
  let u := proj ∘ x
  let r := column (vectorEntry N Z) proj
  have b := PlaneGain.carry_diff ((μ.prod μ).prod Q) N proj
    (fun t => PlaneGain.difference x t.1) (fun t => Z s false t.2) (fun t => Z s true t.2)
  have k := coupled_bound μ μ Q u u (r (s,false)) (r (s,true))
  have combine {y z d p q v : ℝ} (h : y ≤ z + 2)
      (l : z - d ≤ p + q - (v + v)) :
      y - d ≤ 2 * ((p+q)/2 - v) + 2 := by linarith
  simp only [map_add,map_sub,PlaneGain.difference] at b
  dsimp only
  rw [coin_mean]
  exact combine b k

theorem step (inc : Averaged Q P Z N β c)
    (hb : 0 ≤ β) (hc : 0 ≤ c)
    (good : ∀ s, Fits proj (PlaneGain.difference x) N (pairDelta Z s)) :
    let u := proj ∘ x
    let r := column (vectorEntry N Z) proj
    c/2 * ((2-β)*N - GroupGain.cost (μ.prod μ) (GroupGain.gap u u)) ≤
      2 * ((∫ s, joined μ Q u (r s) ∂(P.prod coin)) - GroupGain.cost μ u) + 2 := by
  let u := proj ∘ x
  have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
    (fun s => pair μ Q proj x Z s N)
  have eq : proj ∘ PlaneGain.difference x = GroupGain.gap u u := by
    funext t
    simp only [Function.comp_apply,PlaneGain.difference,map_sub,u,GroupGain.gap]
  have b := affine (μ.prod μ) Q proj (PlaneGain.difference x) P Z inc hb hc good
  unfold revenue at b
  rw [eq] at b
  dsimp only
  rw [integral_prod _ Integrable.of_finite]
  refine b.trans ?_
  simpa only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul] using h

end CutOverlaps.History.Oriented
