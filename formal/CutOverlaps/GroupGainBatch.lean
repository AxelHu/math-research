import CutOverlaps.GroupGainIteration
import CutOverlaps.GroupGainCondition

/-! Conditional entropy of a sum of independent groups. The two values
in each group may be arbitrarily coupled. An independent selector
is retained in the visible label along with the outer randomness. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.GroupGain
open Dictionary Cells

universe u v

abbrev Draw (A B : Type*) (n : ℕ) := (Fin n → A × Bool) × (Fin n → B)

def selected {A B : Type*} (Z : A → Bool → B → ℝ) (n : ℕ) (w : Draw A B n) :=
  ∑ i, Z (w.1 i).1 (w.1 i).2 (w.2 i)

abbrev markedDraw {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) (τ : Measure Bool) (n : ℕ) :=
  (copies (P.prod τ) n).prod (copies Q n)

abbrev draw {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) (n : ℕ) := markedDraw P Q coin n

section
variable {A B : Type*}
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]

def level (Z : A → Bool → B → ℝ) (n L : ℕ) :=
  label (fun w => bin L (selected Z n w))

theorem marked_rate (τ : Measure Bool) [IsProbabilityMeasure τ]
    (Z : A → Bool → B → ℝ) {n : ℕ} (hn : 0 < n) (L : ℕ) :
    rate (P.prod τ) Q (entry L Z) n ≤
      entropy (markedDraw P Q τ n) univ (level Z n L) (label Prod.fst) + loss n := by
  rw [level,conditional_cost]
  have b (s : Fin n → A × Bool) :
      cost (copies Q n) (total (entry L Z) s) ≤
        cost (copies Q n) (fun x => bin L (selected Z n (s,x))) + loss n :=
    carry_sum (copies Q n) hn L (fun x i => Z (s i).1 (s i).2 (x i))
  have t := integral_mono (μ := copies (P.prod τ) n)
    Integrable.of_finite Integrable.of_finite b
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul] at t
  exact t

theorem rounded_rate (Z : A → Bool → B → ℝ) {n : ℕ} (hn : 0 < n) (L : ℕ) :
    rate (P.prod coin) Q (entry L Z) n ≤
      entropy (draw P Q n) univ (level Z n L) (label Prod.fst) + loss n :=
  marked_rate P Q coin Z hn L

end

theorem independent_biased (τ : Measure Bool) [IsProbabilityMeasure τ]
    (pos : ∀ i, 0 < τ.real {i}) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {A : Type u} {B : Type v}
        [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
        [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
        (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
        (Z : A → Bool → B → ℝ),
      (∀ a, Increment Q L δ c (fun b => Z a false b - Z a true b)) →
      (1-3*δ)*L ≤ entropy (markedDraw P Q τ n) univ (level Z n L) (label Prod.fst) := by
  obtain ⟨k,many,large⟩ := schedule hd (mul_pos (reserve_pos τ pos) hc)
  refine ⟨2^k,by positivity,?_⟩
  filter_upwards [large] with L hL
  intro A B _ _ _ _ _ _ P _ Q _ Z inc
  let r := entry L Z
  have h := iterate (Nat.cast_nonneg L) hd (mul_pos (reserve_pos τ pos) hc) hL.1 many
    (rate_nonneg (P.prod τ) Q r 1) (rate_mono (P.prod τ) Q r)
    (fun n hn => biased_doubling P Q (L := L) (δ := δ) (c := c) τ pos Z inc hd.le hc.le hn)
  have b := marked_rate P Q τ Z (n := 2^k) (by positivity) L
  exact le_trans (by linarith only [hL.2] :
    (1-3*δ)*L ≤ (1-2*δ)*L - loss (2^k)) (sub_le_iff_le_add.mpr (h.trans b))

theorem independent_groups {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {A : Type u} {B : Type v}
        [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
        [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
        (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
        (Z : A → Bool → B → ℝ),
      (∀ a, Increment Q L δ c (fun b => Z a false b - Z a true b)) →
      (1-3*δ)*L ≤ entropy (draw P Q n) univ (level Z n L) (label Prod.fst) := by
  have pos (i : Bool) : 0 < coin.real {i} := by rw [coin_mass]; norm_num
  exact independent_biased coin pos hd hc

end CutOverlaps.GroupGain
