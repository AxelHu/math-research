import EntropyIncrements.SlidingMinimum

/-!
# Area comparison on one side of a peak

The minimum argument is an alternative to changing variables in
the formula for the measure of superlevel sets. Integrating the
derivative of cost over shifts accounts for the extra length.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

structure Side {h b : ℝ} (P : Parameters h b) (f g F G : ℝ → ℝ) : Prop where
  df : ∀ t, HasDerivAt F (f t) t
  dg : ∀ t, HasDerivAt G (g t) t
  nonneg : ∀ t, 0 ≤ f t
  cap : ∀ t, f t ≤ b
  unit : ∀ t, g t < 1
  covers : Covers h f g

namespace Side

variable {h b : ℝ} {P : Parameters h b} {f g F G : ℝ → ℝ}
variable (A : Side P f g F G)

def value (P : Parameters h b) (F G : ℝ → ℝ) (t d : ℝ) :=
  G (t+d) - P.k * F t - cost h P.k d

include A

theorem point (t : ℝ) {d : ℝ} (hd : d ∈ Set.Icc 0 P.D) :
    gain h d * odds (f t) ≤ odds (g (t+d)) := by
  have ha := abs_of_nonneg hd.1
  simpa only [gain,ha] using A.covers t d (ha.trans_le (hd.2.trans P.Dl.le))

theorem time_deriv (t d : ℝ) :
    HasDerivAt (fun s => value P F G s d) (g (t+d)-P.k*f t) t := by
  have hs := (A.dg (t+d)).comp t ((hasDerivAt_id' t).add_const d)
  simpa only [Function.comp_def,mul_one] using
    (hs.fun_sub ((A.df t).const_mul P.k)).sub_const (cost h P.k d)

theorem shift_deriv (t : ℝ) {d : ℝ} (hd : d ∈ Set.Icc 0 P.D) :
    HasDerivAt (value P F G t) (g (t+d)-level h P.k d) d := by
  have hs := (A.dg (t+d)).comp d ((hasDerivAt_id' d).const_add t)
  simpa only [Function.comp_def,mul_one] using
    (hs.sub_const (P.k*F t)).fun_sub (cost_deriv (k := P.k) (hd.2.trans_lt P.Dl))

theorem cont (t : ℝ) : ContinuousOn (value P F G t) (Set.Icc 0 P.D) :=
  fun _ hd => (A.shift_deriv t hd).continuousAt.continuousWithinAt

theorem joint : ContinuousOn (fun v : ℝ × ℝ => value P F G v.1 v.2)
    (Set.univ ×ˢ Set.Icc 0 P.D) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr (fun t => (A.df t).continuousAt)
  have hg : Continuous G := continuous_iff_continuousAt.mpr (fun t => (A.dg t).continuousAt)
  have hc : ContinuousOn (cost h P.k) (Set.Icc 0 P.D) :=
    fun _ hd => (cost_deriv (k := P.k) (hd.2.trans_lt P.Dl)).continuousAt.continuousWithinAt
  exact ((hg.comp (continuous_fst.add continuous_snd)).sub
    (continuous_const.mul (hf.comp continuous_fst))).continuousOn.sub
      (hc.comp continuous_snd.continuousOn (fun _ h => h.2))

theorem at_shift_min (t : ℝ) {d : ℝ} (hd : d ∈ Set.Icc 0 P.D)
    (hm : ∀ v ∈ Set.Icc 0 d, value P F G t d ≤ value P F G t v) :
    P.k*f t ≤ g (t+d) ∧
      (g (t+d) ≤ P.k*f t → gain h d * odds (f t) = odds (g (t+d))) :=
  P.compare hd (A.nonneg t) (A.cap t) (A.unit _) (A.point t hd)
    (fun hd' => sub_nonpos.mp (left_minimum hd' (A.shift_deriv t hd) hm))

theorem carry {a z : ℝ}
    (start : ∀ d ∈ Set.Icc 0 P.D, z ≤ value P F G a d)
    {t d : ℝ} (hat : a ≤ t) (hd : d ∈ Set.Icc 0 P.D) : z ≤ value P F G t d :=
  propagate A.joint (fun u v _ => A.time_deriv u v)
    (fun u _ _ hv hm => sub_nonneg.mpr (A.at_shift_min u hv hm).1) start hat hd

theorem from_peak {a : ℝ} (ha : f a = b)
    {t d : ℝ} (hat : a ≤ t) (hd : d ∈ Set.Icc 0 P.D) :
    G a - P.k*F a ≤ value P F G t d := by
  apply A.carry _ hat hd
  have hm : MonotoneOn (value P F G a) (Set.Icc 0 P.D) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (A.cont a)
      (fun _ hu => (A.shift_deriv a (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    have he := A.point a (interior_subset hu)
    rw [ha] at he
    exact sub_nonneg.mpr (P.start (interior_subset hu) (A.unit _) he)
  intro v hv
  have hi := hm (show 0 ∈ Set.Icc 0 P.D from ⟨le_rfl,P.Dp.le⟩) hv hv.1
  simpa only [value,add_zero,cost_zero,sub_zero] using hi

end Side
end IntervalCost
end EntropyIncrements
