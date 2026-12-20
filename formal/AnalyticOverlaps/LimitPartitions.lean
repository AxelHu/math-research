import AnalyticOverlaps.LimitGap

/-! The abstract entropy computation applied to the actual edge
partitions of the length-n products. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ A S : Type*} {a n M : ℕ} [MetricSpace A]

def atLevel (M a n r : ℕ) : A → Set A :=
  component (edgeRadius M n (scale a n r))

lemma level_nested (M a n r : ℕ) :
    Refines (atLevel (A := A) M a n (r+1)) (atLevel M a n r) :=
  component_refines (edgeRadius_anti M n
    (Nat.cast_le.mpr (scale_mono a n (Nat.le_succ r))))

lemma level_exact [Fintype A] (ha : 1 ≤ a) (hn : 1 ≤ n) (M : ℕ) :
    ∀ᶠ r in atTop, Function.Injective (atLevel (A := A) M a n r) := by
  apply components_exact
  have h := (tiny_tendsto.comp (scale_atTop_level ha hn)).div_const ((M : ℝ)^n)
  rw [zero_div] at h
  exact h

lemma level_diameter [Fintype A] (hM : 0 < M) (hcard : (Fintype.card A : ℝ) ≤ (M : ℝ)^n)
    {x y : A} {r : ℕ} (he : atLevel M a n r x = atLevel M a n r y) :
    dist x y ≤ tiny (scale a n r) := by
  have h := component_diameter (edgeRadius_nonneg _ _ _) he
  refine h.trans ((mul_le_mul_of_nonneg_right hcard (edgeRadius_nonneg _ _ _)).trans_eq ?_)
  exact mul_div_cancel₀ _ (show (M : ℝ)^n ≠ 0 by positivity)

variable [Fintype Λ] {p : Λ → ℝ}

def qLabel (π : Row Λ n → A) (a r : ℕ) :=
  atLevel (Fintype.card Λ) a n r ∘ π

def slotGain (p : Λ → ℝ) (π : Row Λ n → A) (a r : ℕ) :=
  gain (wordLaw p n) (qLabel π a) r

lemma slotGain_nonneg (hp : ∀ i, 0 < p i) (π : Row Λ n → A) (a r : ℕ) :
    0 ≤ slotGain p π a r :=
  entropy_nonneg (wordLaw_pos hp n) _ _

theorem slotGain_sum [Fintype A] (hp : ∀ i, 0 < p i) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (π : Row Λ n → A) :
    HasSum (slotGain p π a)
      (info (wordLaw p n) π - info (wordLaw p n) (qLabel π a 0)) := by
  apply hasSum_gain (wordLaw_pos hp n)
  · exact fun r x y h => level_nested (Fintype.card Λ) a n r (π x) (π y) h
  · exact fun r _ _ h => congrArg (atLevel (Fintype.card Λ) a n r) h
  filter_upwards [level_exact (A := A) ha hn (Fintype.card Λ)] with r hr
  exact fun _ _ he => hr he

/-- Only a report at exponent a+1 is needed to control the first
component entropy. The report need not factor through the product. -/
lemma initial_info [Nonempty Λ] (hp : ∀ i, 0 < p i) (ha : 1 ≤ a)
    (hn : Fintype.card Λ ≤ n) (π : Row Λ n → A) (R : Row Λ n → S)
    (hR : ∀ x y, R y = R x → dist (π y) (π x) ≤ tiny (scale (a+1) n 0)) :
    info (wordLaw p n) (qLabel π a 0) ≤ info (wordLaw p n) R := by
  apply info_mono (wordLaw_pos hp n)
  intro x y he
  exact close_component ((hR x y he).trans (initial_radius Fintype.card_pos ha hn))

end AnalyticOverlaps.Limit
