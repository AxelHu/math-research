import EntropyIncrements.Side

/-!
# What equality would require on the right of the last peak

An interior contact forces the logarithm of the odds to have
derivative minus two. A differentiable profile at its last
positive peak cannot have such contacts immediately to its right.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

theorem slope_of_contact {h d t r : ℝ} {f g : ℝ → ℝ}
    (hc : Covers h f g) (hp : 0 < d) (hd : d < h/2)
    (hf : f t < 1) (df : HasDerivAt f r t)
    (he : gain h d * odds (f t) = odds (g (t+d))) :
    r + 2*f t*(1-f t) = 0 := by
  let B (s : ℝ) := exp (h-2*(t+d-s)) * (f s / (1-f s))
  have hm : IsLocalMax B t := by
    have ho : Continuous (fun s : ℝ => t+d-s) := continuous_const.sub continuous_id
    have hn : t+d-t ∈ Set.Ioo (0:ℝ) (h/2) := by simpa only [add_sub_cancel_left] using
      (show d ∈ Set.Ioo (0:ℝ) (h/2) from ⟨hp,hd⟩)
    have nh := ho.continuousAt.eventually (isOpen_Ioo.eventually_mem hn)
    filter_upwards [nh] with s hs
    have ha : |t+d-s| = t+d-s := abs_of_pos hs.1
    have hh := hc s (t+d-s) (ha.trans_le hs.2.le)
    rw [ha,add_sub_cancel,← he] at hh
    simpa only [B,add_sub_cancel_left,odds,gain] using hh
  have h₁ := ((((hasDerivAt_id' t).const_sub (t+d)).const_mul 2).const_sub h).exp
  have h₂ := df.fun_div (df.const_sub 1) (sub_ne_zero.mpr hf.ne')
  have ht := hm.hasDerivAt_eq_zero (h₁.fun_mul h₂)
  rw [add_sub_cancel_left] at ht
  have h₃ : 0 < 1-f t := sub_pos.mpr hf
  field_simp at ht
  rw [mul_zero] at ht
  linarith only [(mul_eq_zero.mp ht).resolve_left (exp_pos _).ne']

namespace Side

variable {h b : ℝ} {P : Parameters h b} {f g F G : ℝ → ℝ}
variable (A : Side P f g F G)

include A

theorem strict_at {a t r : ℝ} (ha : f a = b) (ht : a < t)
    (hf : f t ∈ Set.Ioo (0:ℝ) b) (df : HasDerivAt f r t)
    (hs : 0 < r + 2*f t*(1-f t)) {d : ℝ} (hd : d ∈ Set.Icc 0 P.D) :
    G a - P.k*F a < value P F G t d := by
  apply lt_of_le_of_ne (A.from_peak ha ht.le hd)
  intro eq
  have hm (v : ℝ) (hv : v ∈ Set.Icc 0 d) : value P F G t d ≤ value P F G t v :=
    eq.ge.trans (A.from_peak ha ht.le ⟨hv.1,hv.2.trans hd.2⟩)
  have hg : g (t+d) ≤ P.k*f t := by
    apply sub_nonpos.mp
    exact left_minimum ht (A.time_deriv t d)
      (fun _ hv => eq.ge.trans (A.from_peak ha hv.1 hd))
  have he := (A.at_shift_min t hd hm).2 hg
  have hp := P.positive_shift hd hf.1 hf.2 (A.unit _) (A.point t hd) hg
  exact hs.ne' (slope_of_contact A.covers hp (hd.2.trans_lt P.Dl) (hf.2.trans P.bl) df he)

theorem strict_carry {a t r : ℝ} (ha : f a = b) (ht : a < t)
    (hf : f t ∈ Set.Ioo (0:ℝ) b) (df : HasDerivAt f r t)
    (hs : 0 < r + 2*f t*(1-f t)) :
    ∃ z, G a - P.k*F a < z ∧ ∀ u, t ≤ u → z ≤ value P F G u P.D := by
  obtain ⟨d,hd,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr P.Dp.le) (A.cont t)
  refine ⟨_,A.strict_at ha ht hf df hs hd,?_⟩
  intro u hu
  exact A.carry (fun _ hv => hm hv) hu ⟨P.Dp.le,le_rfl⟩

end Side
end IntervalCost
end EntropyIncrements
