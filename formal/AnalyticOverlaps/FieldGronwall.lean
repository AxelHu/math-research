import AnalyticOverlaps.FieldGrowth

/-!
# A uniform Euler estimate up to the final time

The same discrete estimate keeps the computed points inside the compact
tube where all the word comparisons and inverse tests are valid.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω J K L : Set ℂ}
variable {f A : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {r C η T t ε : ℝ} {n : ℕ}

structure Schedule (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (K L : Set ℂ) (f A : ℂ → ℂ)
    (r C η T t ε : ℝ) : Prop where
  tube : FlowTube Ω K L f r C
  step : Side Ω φ L η t f A
  time : 0 < t
  tolerance : 0 < η
  inside : C * t ≤ r
  error : C * (C * t) ≤ η
  small : η ≤ ε / 2
  total : 2 * η * Real.exp (C * T) ≤ min r (ε / 2)

lemma Schedule.estimate (h : Schedule Ω φ K L f A r C η T t ε)
    (hp : Paths f J K T X) {x : ℂ} (hx : x ∈ J) (hn : n * t ≤ T) :
    ‖A^[n] x - X (n * t) x‖ ≤ drift C η (n * t) := by
  have ht := h.time
  have hC := h.tube.positive
  induction n with
  | zero => simp [drift, hp.start x hx]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    have hn' : n * t ≤ T := by linarith
    have he := ih hn'
    have hr := he.trans ((drift_bound hC h.tolerance hn').trans
      (h.total.trans (min_le_left _ _)))
    rw [iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
    apply (hp.one_step h.tube h.step ht h.inside h.error hx (by positivity) hn hr).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl).trans
      (drift_step h.tube.big h.tolerance ht _)

lemma Schedule.control (h : Schedule Ω φ K L f A r C η T t ε)
    (hp : Paths f J K T X) {x : ℂ} (hx : x ∈ J) (hn : n * t ≤ T) :
    A^[n] x ∈ L ∧ ‖A^[n] x - X (n * t) x‖ ≤ ε / 2 := by
  have ht := h.time
  have he := (h.estimate hp hx hn).trans
    ((drift_bound h.tube.positive h.tolerance hn).trans h.total)
  exact ⟨(h.tube.near _ (hp.inside _ hx _ ⟨by positivity, hn⟩) _ (he.trans (min_le_left _ _))).1,
    he.trans (min_le_right _ _)⟩

lemma Schedule.analytic (h : Schedule Ω φ K L f A r C η T t ε)
    (hp : Paths f J K T X) (hn : n * t ≤ T) : AnalyticOnNhd ℂ (A^[n]) J := by
  induction n with
  | zero => exact analyticOnNhd_id
  | succ n ih =>
    have hn' : n * t ≤ T := by
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      linarith [h.time]
    rw [iterate_succ']
    exact h.step.analytic.comp (ih hn') (fun _ hz => (h.control hp hz hn').1)

/-- A fixed elementary list is repeated N times. Each block starts
at time n·t, and all its intermediate prefixes may be assigned that
time. The next block starts at time (n+1)·t. -/
def Follows (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (J K : Set ℂ) (T : ℝ)
    (X : ℝ → ℂ → ℂ) (ε : ℝ) : Prop :=
  ∃ (N : ℕ) (t : ℝ) (w : List (ℂ → ℂ)), 0 < N ∧ 0 < t ∧ t ≤ ε ∧ N * t = T ∧
    (∀ a ∈ w, Letter Ω φ K ε a) ∧
    AnalyticOnNhd ℂ ((run w)^[N]) J ∧
    (∀ x ∈ J, ‖(run w)^[N] x - X T x‖ ≤ ε) ∧
    (∀ n : ℕ, n ≤ N → ∀ x ∈ J,
      (run w)^[n] x ∈ Ω ∧ ‖(run w)^[n] x - X (n * t) x‖ ≤ ε) ∧
    (∀ n : ℕ, n < N → ∀ u v, w = u ++ v → ∀ x ∈ J,
      run u ((run w)^[n] x) ∈ Ω ∧
      ‖run u ((run w)^[n] x) - X (n * t) x‖ ≤ ε)

theorem Schedule.follows (h : Schedule Ω φ K L f A r C η T t ε)
    (hp : Paths f J K T X) (hn : 0 < n) (ht : t ≤ ε) (hfinal : n * t = T) :
    Follows Ω φ J K T X ε := by
  obtain ⟨w, hw, hl, hpre⟩ := h.step.trace
  have htime {m : ℕ} (hm : m ≤ n) : m * t ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) h.time.le).trans_eq hfinal
  have hε : ε / 2 ≤ ε := by linarith [h.time]
  refine ⟨n, t, w, hn, h.time, ht, hfinal, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ha => (hl a ha).mono h.tube.inner (h.small.trans hε)
  · rw [hw]
    exact h.analytic hp hfinal.le
  · intro x hx
    rw [hw, ← hfinal]
    exact (h.control hp hx hfinal.le).2.trans hε
  · intro m hm x hx
    rw [hw]
    obtain ⟨h₁, h₂⟩ := h.control hp hx (htime hm)
    exact ⟨h.tube.outer h₁, h₂.trans hε⟩
  · intro m hm u v heq x hx
    rw [hw]
    obtain ⟨h₁, h₂⟩ := h.control hp hx (htime hm.le)
    obtain ⟨h₃, h₄⟩ := hpre u v heq
    refine ⟨h₃ h₁, ?_⟩
    rw [← dist_eq_norm]
    apply (dist_triangle _ (A^[m] x) _).trans
    rw [dist_eq_norm, dist_eq_norm]
    linarith [h₄ _ h₁, h.small]

end AnalyticOverlaps.Field
