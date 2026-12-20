import AnalyticOverlaps.FieldTube

/-!
# Error growth for a repeated infinitesimal trace

The exponential envelope is evaluated at physical times. It does
not depend on the number of elementary letters in an implementation
of the one-step map.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

def drift (C η s : ℝ) : ℝ := 2 * η * (Real.exp (C * s) - 1)

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω J K L : Set ℂ}
variable {f A : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {r C η T t s : ℝ}

lemma drift_step (hC : 1 ≤ C) (hη : 0 < η) (ht : 0 < t) (s : ℝ) :
    (1 + C * t) * drift C η s + 2 * η * t ≤ drift C η (s + t) := by
  unfold drift
  rw [mul_add C, Real.exp_add]
  have hu : 1 + C * t ≤ Real.exp (C * t) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * η * Real.exp (C * s) by positivity)
  have hv := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2 * η * t by positivity)
  linarith

lemma drift_bound (hC : 0 < C) (hη : 0 < η) (hs : s ≤ T) :
    drift C η s ≤ 2 * η * Real.exp (C * T) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sub_le_self _ zero_le_one).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hC.le))

lemma Paths.one_step (h : Paths f J K T X) (hb : FlowTube Ω K L f r C)
    (hA : Side Ω φ L η t f A) (ht : 0 < t) (hr : C * t ≤ r) (hη : C * (C * t) ≤ η)
    {x y : ℂ} (hx : x ∈ J) (hs : 0 ≤ s) (hs' : s + t ≤ T)
    (hy : ‖y - X s x‖ ≤ r) :
    ‖A y - X (s + t) x‖ ≤ (1 + C * t) * ‖y - X s x‖ + 2 * η * t := by
  have hx' := h.inside _ hx s ⟨hs, by linarith⟩
  obtain ⟨hm, hd⟩ := hb.near _ hx' _ hy
  have hloc := (h.local_error hb hx hs ht.le hs' hr).trans
    (mul_le_mul_of_nonneg_right hη ht.le)
  have hid : A y - X (s + t) x =
      (A y - y - (t : ℂ) * f y) +
      (y - X s x + (t : ℂ) * (f y - f (X s x))) -
      (X (s + t) x - X s x - (t : ℂ) * f (X s x)) := by ring
  have hvel : ‖(t : ℂ) * (f y - f (X s x))‖ ≤ t * (C * ‖y - X s x‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hd ht.le
  rw [hid]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hA.estimate _ hm) ((norm_add_le _ _).trans
      (add_le_add le_rfl hvel)))) hloc).trans
  exact le_of_eq (by ring)

end AnalyticOverlaps.Field
