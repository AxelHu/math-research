import CutOverlaps.PlaneGainDouble
import CutOverlaps.PlaneGainHypothesis
import CutOverlaps.GroupGainBatch

/-! Select a bounded number of independent groups before choosing
the precision. Both coordinates are priced jointly, so no independence
of real and imaginary parts is required. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells

universe u v

section
variable {A B : Type*}
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]

def planeLevel (Z : A → Bool → B → ℂ) (n L : ℕ) :=
  label (fun w => planeBin L (selected Z n w))

theorem round_batch (τ : Measure Bool) [IsProbabilityMeasure τ]
    (Z : A → Bool → B → ℂ) {n : ℕ} (hn : 0 < n) (L : ℕ) :
    slope (P.prod τ) Q (vectorEntry L Z) n ≤
      entropy (markedDraw P Q τ n) univ (planeLevel Z n L) (label Prod.fst) + 2 * loss n := by
  rw [planeLevel,conditional_cost]
  have b (s : Fin n → A × Bool) :
      GroupGain.cost (copies Q n) (tower (vectorEntry L Z) s) ≤
        GroupGain.cost (copies Q n) (fun x => planeBin L (selected Z n (s,x))) + 2 * loss n :=
    carry_all (copies Q n) hn L (fun x i => Z (s i).1 (s i).2 (x i))
  have t := integral_mono (μ := copies (P.prod τ) n)
    Integrable.of_finite Integrable.of_finite b
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul] at t
  exact t

end

theorem independent (τ : Measure Bool) [IsProbabilityMeasure τ]
    (pos : ∀ i, 0 < τ.real {i}) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {A : Type u} {B : Type v}
        [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
        [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
        (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
        (Z : A → Bool → B → ℂ),
      (∀ a, PlaneIncrement Q L δ c (fun b => Z a false b - Z a true b)) →
      (2-3*δ)*L ≤ entropy (markedDraw P Q τ n) univ (planeLevel Z n L) (label Prod.fst) := by
  have d := mul_pos (reserve_pos τ pos) (half_pos hc)
  obtain ⟨k,many,large⟩ := schedule (half_pos hd) d
  refine ⟨2^k,by positivity,?_⟩
  filter_upwards [large] with L hL
  intro A B _ _ _ _ _ _ P _ Q _ Z inc
  let r := vectorEntry L Z
  let t := slope (P.prod τ) Q r
  have nn : 0 ≤ t 1 := integral_nonneg fun _ => cost_nonneg _ _
  have mono : Monotone (fun n => t n/2) := fun _ _ le =>
    div_le_div_of_nonneg_right (increasing (P.prod τ) Q r le) (by norm_num)
  have h := GroupGain.iterate (Nat.cast_nonneg L) (half_pos hd) d hL.1 many
    (div_nonneg nn (by norm_num : (0 : ℝ) ≤ 2)) mono
    (fun n hn => plane_double P Q (L := L) (δ := δ) (c := c) τ pos Z inc hd.le hc.le hn)
  have b : t (2^k) ≤ _ := round_batch P Q τ Z (n := 2^k) (by positivity) L
  linarith only [hL.2,h,b]

end CutOverlaps.PlaneGain
