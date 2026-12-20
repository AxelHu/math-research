import AnalyticOverlaps.FieldSegment

/-!
# Distinct words at a superexponential observation scale

With a finite alphabet the word lengths tend to infinity automatically.
The observation bound may include a fixed Lipschitz constant, as when
passing through the linearizing coordinate.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι} {e : ℕ → ℝ}
variable {J : Set ℂ} {D c : ℝ}

/-- Supremum bounds whose logarithm divided by the word length tends
to minus infinity. Distinctness is tested as maps, not just as lists. -/
structure FastOn (φ : ι → ℂ → ℂ) (p q : ℕ → List ι) (J : Set ℂ)
    (D : ℝ) (e : ℕ → ℝ) : Prop where
  length : ∀ j, (p j).length = (q j).length
  constant : 0 < D
  distinct : ∀ᶠ j : ℕ in atTop, ¬ EqOn (word φ (p j)) (word φ (q j)) J
  bound : ∀ᶠ j : ℕ in atTop, ∀ z ∈ J, ‖word φ (q j) z - word φ (p j) z‖ ≤ D * e j
  logarithm : Tendsto (fun j => -Real.log (e j) / (p j).length) atTop atTop

lemma FastOn.positive (h : FastOn φ p q J D e) :
    ∀ᶠ j : ℕ in atTop, 0 < (p j).length ∧ 0 < e j := by
  filter_upwards [h.distinct, h.bound] with j hn hb
  constructor
  · by_contra! hzero
    have hp : p j = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : q j = [] := List.length_eq_zero_iff.mp (by have := h.length j; omega)
    rw [hp, hq] at hn
    exact hn (fun _ _ => rfl)
  · by_contra! hzero
    apply hn
    intro z hz
    have hl := (hb z hz).trans (mul_nonpos_of_nonneg_of_nonpos h.constant.le hzero)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _)))).symm

lemma FastOn.geometric (h : FastOn φ p q J D e) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, D * e j ≤ c ^ (p j).length := by
  have hp := h.constant
  filter_upwards [h.positive, h.logarithm.eventually
    (eventually_ge_atTop (|Real.log D| - Real.log c))] with j hj hlog
  have hn : (1 : ℝ) ≤ (p j).length := by exact_mod_cast hj.1
  have hr : 0 < ((p j).length : ℝ) := by linarith
  have hl := (le_div_iff₀ hr).mp hlog
  rw [← Real.log_le_log_iff (mul_pos hp hj.2) (pow_pos hc _), Real.log_mul hp.ne' hj.2.ne',
    Real.log_pow]
  linarith [show Real.log D ≤ |Real.log D| * (p j).length from
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hn)]

lemma FastOn.vanishes (h : FastOn φ p q J D e) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, D * e j < δ := by
  let u := min 1 (δ / 2)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [h.geometric hu, h.positive] with j hj hp
  have hpow := pow_le_pow_of_le_one hu.le (min_le_left _ _) (show 1 ≤ (p j).length from hp.1)
  rw [pow_one] at hpow
  exact hj.trans_lt (hpow.trans_lt ((min_le_right _ _).trans_lt (by linarith)))

lemma finite_short [Finite ι] (m : ℕ) : {w : List ι | w.length ≤ m}.Finite := by
  induction m with
  | zero =>
    apply (Set.finite_singleton ([] : List ι)).subset
    intro w hw
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  | succ m ih =>
    have hset := ((Set.finite_univ (α := ι)).prod ih).image
      (fun a : ι × List ι => a.1 :: a.2)
    apply (hset.insert []).subset
    rintro (_|⟨i, w⟩) hw
    · exact Or.inl rfl
    · exact Or.inr ⟨(i, w), ⟨mem_univ _, Nat.le_of_succ_le_succ hw⟩, rfl⟩

lemma FastOn.avoids (h : FastOn φ p q J D e) (u v : List ι) :
    ∀ᶠ j : ℕ in atTop, ¬ (p j = u ∧ q j = v) := by
  by_cases he : EqOn (word φ u) (word φ v) J
  · filter_upwards [h.distinct] with j hj hv
    exact hj (by rw [hv.1, hv.2]; exact he)
  have hw : ∃ z ∈ J, word φ v z ≠ word φ u z := by
    by_contra! hz
    exact he (fun z h => (hz z h).symm)
  obtain ⟨z, hz, hn⟩ := hw
  filter_upwards [h.vanishes (norm_pos_iff.mpr (sub_ne_zero.mpr hn)), h.bound] with j hs hb hv
  have hm := hb z hz
  rw [hv.1, hv.2] at hm
  exact (not_lt.mpr hm) hs

theorem FastOn.grows [Finite ι] (h : FastOn φ p q J D e) :
    Tendsto (fun n => (p n).length) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  let K := {w : List ι | w.length ≤ m}
  letI : Fintype K := (finite_short m).fintype
  have he : ∀ᶠ j in atTop, ∀ u v : K, ¬ (p j = u.val ∧ q j = v.val) :=
    eventually_all.mpr fun u => eventually_all.mpr fun v => h.avoids _ _
  filter_upwards [he] with j hj
  by_contra! hn
  have hq : (q j).length ≤ m := by rw [← h.length j]; exact hn.le
  exact hj ⟨p j, hn.le⟩ ⟨q j, hq⟩ ⟨rfl, rfl⟩

lemma FastOn.segment [Finite ι] (h : FastOn φ p q J D e) {b : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, b * (t : ℂ) ∈ J) :
    FastSegment φ p q b := by
  refine ⟨h.grows, ?_⟩
  intro c hc _
  filter_upwards [h.bound, h.geometric hc] with j hj hg t ht
  exact (hj _ (hseg _ ht)).trans hg

end AnalyticOverlaps.Field
