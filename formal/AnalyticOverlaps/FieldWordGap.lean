import AnalyticOverlaps.FieldInterval

/-!
# The actual supremum norm and failure of exponential separation

Word comparisons are between different maps on the interval. Equal
maps represented by different lists are allowed and do not count as
a pair in the failure of the lower bound.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*}

def wordGap (φ : ι → ℂ → ℂ) (I : Set ℂ) (p q : List ι) : ℝ :=
  sSup ((fun z => ‖word φ q z - word φ p z‖) '' I)

def ExponentialLower (φ : ι → ℂ → ℂ) (I : Set ℂ) : Prop :=
  ∃ c > 0, ∀ p q : List ι, p.length = q.length → ¬ EqOn (word φ p) (word φ q) I →
    c ^ p.length ≤ wordGap φ I p q

variable {φ : ι → ℂ → ℂ} {I : Set ℂ} {l r : ℝ}

lemma norm_le_gap (hb : Bornology.IsBounded I) (hm : ∀ j, MapsTo (φ j) I I)
    (p q : List ι) (z : ℂ) (hz : z ∈ I) :
    ‖word φ q z - word φ p z‖ ≤ wordGap φ I p q := by
  obtain ⟨R, _, hR⟩ := hb.subset_closedBall_lt 0 (0 : ℂ)
  apply le_csSup _ (mem_image_of_mem (fun w => ‖word φ q w - word φ p w‖) hz)
  refine ⟨R + R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (norm_sub_le _ _).trans
    (add_le_add (mem_closedBall_zero_iff.mp (hR (word_maps hm q hx)))
      (mem_closedBall_zero_iff.mp (hR (word_maps hm p hx))))

lemma gap_positive (hb : Bornology.IsBounded I) (hm : ∀ j, MapsTo (φ j) I I)
    {p q : List ι} (hne : ¬ EqOn (word φ p) (word φ q) I) : 0 < wordGap φ I p q := by
  by_contra! hle
  apply hne
  intro z hz
  have hl := (norm_le_gap hb hm p q z hz).trans hle
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _)))).symm

lemma fast_of_gap (hb : Bornology.IsBounded I) (hm : ∀ j, MapsTo (φ j) I I)
    {p q : ℕ → List ι} (heq : ∀ n, (p n).length = (q n).length)
    (hd : ∀ᶠ n : ℕ in atTop, ¬ EqOn (word φ (p n)) (word φ (q n)) I)
    (hlog : Tendsto (fun n => -Real.log (wordGap φ I (p n) (q n)) / (p n).length)
      atTop atTop) :
    FastOn φ p q I 1 (fun n => wordGap φ I (p n) (q n)) := by
  refine ⟨heq, zero_lt_one, hd, Eventually.of_forall ?_, hlog⟩
  intro n z hz
  rw [one_mul]
  exact norm_le_gap hb hm _ _ z hz

theorem fast_of_no_lower (hb : Bornology.IsBounded I) (hm : ∀ j, MapsTo (φ j) I I)
    (h : ¬ ExponentialLower φ I) :
    ∃ p q : ℕ → List ι, FastOn φ p q I 1 (fun n => wordGap φ I (p n) (q n)) := by
  unfold ExponentialLower at h
  push Not at h
  choose p q heq hne hgap using fun n : ℕ => h _ (Real.exp_pos (-(n : ℝ)))
  refine ⟨p, q, fast_of_gap hb hm heq (Eventually.of_forall hne) ?_⟩
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Eventually.of_forall
  intro n
  have hn : 0 < (p n).length := by
    by_contra! hz
    have hp : p n = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : q n = [] := List.length_eq_zero_iff.mp (by have := heq n; omega)
    exact hne n (by rw [hp, hq]; exact fun _ _ => rfl)
  have ht : 0 < ((p n).length : ℝ) := Nat.cast_pos.mpr hn
  have hl := Real.log_lt_log (gap_positive hb hm (hne n)) (hgap n)
  rw [Real.log_pow, Real.log_exp] at hl
  exact (le_div_iff₀ ht).mpr (by linarith)

variable [Finite ι]

theorem interval_alternative (hlr : l < r) (hφ : ∀ j, IntervalBranch l r (φ j))
    (hfix : ¬ ∃ x : ℝ, x ∈ Icc l r ∧ ∀ j, φ j x = x) (i : ι)
    {p q : ℕ → List ι} (heq : ∀ n, (p n).length = (q n).length)
    (hd : ∀ᶠ n : ℕ in atTop, ¬ EqOn (word φ (p n)) (word φ (q n)) (realInterval l r))
    (hlog : Tendsto (fun n => -Real.log (wordGap φ (realInterval l r) (p n) (q n)) /
      (p n).length) atTop atTop) :
    SimultaneouslyProjective (realInterval l r) φ ∨
      ∃ s H, IntervalModel (realInterval l r) φ i s H :=
  (fast_of_gap (realInterval.compact l r).isBounded (fun j => (hφ j).maps) heq hd hlog)
    |>.interval hlr hφ hfix i

theorem no_lower_alternative (hlr : l < r) (hφ : ∀ j, IntervalBranch l r (φ j))
    (hfix : ¬ ∃ x : ℝ, x ∈ Icc l r ∧ ∀ j, φ j x = x) (i : ι)
    (h : ¬ ExponentialLower φ (realInterval l r)) :
    SimultaneouslyProjective (realInterval l r) φ ∨
      ∃ s H, IntervalModel (realInterval l r) φ i s H := by
  obtain ⟨_, _, hf⟩ := fast_of_no_lower (realInterval.compact l r).isBounded
    (fun j => (hφ j).maps) h
  exact hf.interval hlr hφ hfix i

end AnalyticOverlaps.Field
