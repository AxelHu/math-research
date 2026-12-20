import AnalyticOverlaps.FieldTrack

/-!
# Finite tests for infinitesimal reachability

The two traces are tested on one compact set with positive time t.
The displacements at their endpoints have error εt. Every intermediate
position, and each primitive comparison on the full guard set, has
error at most ε. These two tolerances play different roles.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K L : Set ℂ} {ε η t : ℝ}
variable {f g A B : ℂ → ℂ}

structure Side (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (K : Set ℂ)
    (ε t : ℝ) (f A : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ A K
  trace : Trace Ω φ K ε A
  estimate : ∀ z ∈ K, ‖A z - z - (t : ℂ) * f z‖ ≤ ε * t

structure Trial (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (K : Set ℂ)
    (ε t : ℝ) (f A B : ℂ → ℂ) : Prop where
  positive : 0 < t
  up : Side Ω φ K ε t f A
  down : Side Ω φ K ε t (-f) B
  left : LeftInvOn B A K
  right : LeftInvOn A B K

def Available (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ ε : ℝ, 0 < ε →
    ∃ (t : ℝ) (A B : ℂ → ℂ), t ≤ ε ∧ Trial Ω φ K ε t f A B

lemma Side.mono (h : Side Ω φ L η t f A) (ht : 0 ≤ t) (hk : K ⊆ L) (he : η ≤ ε) :
    Side Ω φ K ε t f A :=
  ⟨h.analytic.mono hk, h.trace.mono hk he, fun _ hz =>
    (h.estimate _ (hk hz)).trans (mul_le_mul_of_nonneg_right he ht)⟩

lemma Trial.mono (h : Trial Ω φ L η t f A B) (hk : K ⊆ L) (he : η ≤ ε) :
    Trial Ω φ K ε t f A B :=
  ⟨h.positive, h.up.mono h.positive.le hk he, h.down.mono h.positive.le hk he,
    fun _ hz => h.left (hk hz), fun _ hz => h.right (hk hz)⟩

lemma Trial.negative (h : Trial Ω φ K ε t f A B) : Trial Ω φ K ε t (-f) B A :=
  ⟨h.positive, h.down, by rw [neg_neg]; exact h.up, h.right, h.left⟩

lemma Side.convert (h : Side Ω φ K η t f A) (ht : 0 < t)
    (he : η ≤ ε) (hfg : ∀ z ∈ K, ‖f z - g z‖ ≤ ε - η) : Side Ω φ K ε t g A := by
  refine ⟨h.analytic, h.trace.mono Subset.rfl he, ?_⟩
  intro z hz
  rw [show A z - z - (t : ℂ) * g z =
    A z - z - (t : ℂ) * f z + (t : ℂ) * (f z - g z) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  exact (add_le_add (h.estimate _ hz) (mul_le_mul_of_nonneg_left (hfg _ hz) ht.le)).trans
    (le_of_eq (by ring))

lemma Trial.convert (h : Trial Ω φ K η t f A B)
    (he : η ≤ ε) (hfg : ∀ z ∈ K, ‖f z - g z‖ ≤ ε - η) : Trial Ω φ K ε t g A B := by
  refine ⟨h.positive, h.up.convert h.positive he hfg, h.down.convert h.positive he ?_,
    h.left, h.right⟩
  intro z hz
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  exact hfg z hz

theorem available_closed {F : MapSeq} (h : ∀ j, Available Ω φ (F j)) (hl : LocalLimit Ω F f) :
    Available Ω φ f := by
  intro K hc hk ε he
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨j, hj⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hl K hc hk)) _ hp).exists
  obtain ⟨t, A, B, ht, htrial⟩ := h j K hc hk _ hp
  refine ⟨t, A, B, by linarith, htrial.convert (by linarith) ?_⟩
  intro z hz
  rw [← dist_eq_norm, dist_comm]
  linarith [hj z hz]

end AnalyticOverlaps.Field
