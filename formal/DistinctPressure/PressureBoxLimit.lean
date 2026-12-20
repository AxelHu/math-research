import DistinctPressure.PressureBox

/-! The ordinary limit of logarithmic covering quotients. This makes the
box statement independent of the choice of critical-exponent notation. -/

noncomputable section
namespace DistinctPressure.Pressure.Covers
open Metric Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] {K : Set X} {d a b s C : ℝ}

/-- Covering quotients on positive radii. The finite-cover hypotheses
below ensure that converting the internal covering number to a natural
number loses no information at any radius used in the limit. -/
def quotient (K : Set X) (r : ℝ) : ℝ :=
  Real.log (coveringNumber r.toNNReal K).toNat / (-Real.log r)

theorem Cost.exact {r : ℝ} (h : Cost K s C r.toNNReal) (hne : K.Nonempty) (hr : 0 < r) :
    let N := coveringNumber r.toNNReal K
    ↑N.toNat = N ∧ 1 ≤ (N.toNat : ℝ) ∧ (N.toNat : ℝ) * r ^ s ≤ C := by
  obtain ⟨k, hk, hc⟩ := h
  have hf := ENat.coe_toNat (ne_of_lt (hk.trans_lt (ENat.coe_lt_top k)))
  have hp := coveringNumber_pos_iff (ε := r.toNNReal) |>.mpr hne
  rw [← hf] at hp
  have hnat : 0 < (coveringNumber r.toNNReal K).toNat := by exact_mod_cast hp
  rw [Real.coe_toNNReal _ hr.le] at hc
  refine ⟨hf, by exact_mod_cast (show 1 ≤ _ from hnat), ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ENat.toNat_le_of_le_coe hk))
    (Real.rpow_nonneg hr.le s)).trans hc

theorem uniform_below (hb : 0 < b) (hupper : upperBox K < ENNReal.ofReal b) :
    ∃ s : ℝ, s < b ∧ Uniform K s := by
  obtain ⟨s, hs⟩ := iInf_lt_iff.mp hupper
  obtain ⟨_, hs'⟩ := iInf_lt_iff.mp hs
  obtain ⟨h, hlt⟩ := iInf_lt_iff.mp hs'
  exact ⟨s, (ENNReal.ofReal_lt_ofReal_iff hb).mp hlt, h⟩

theorem eventually_below (hne : K.Nonempty) (hb : 0 < b)
    (hupper : upperBox K < ENNReal.ofReal b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), quotient K r < b := by
  obtain ⟨s, hs, C, hc⟩ := uniform_below hb hupper
  have hp := sub_pos.mpr hs
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), C * r ^ (b-s) < 1 := by
    have ht := ((Real.continuous_rpow_const hp.le).continuousAt
      (x := (0 : ℝ))).tendsto.const_mul C
    have hzero : C * (0 : ℝ) ^ (b-s) < 1 := by simp [Real.zero_rpow hp.ne']
    exact ht.eventually (eventually_lt_nhds hzero)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hsmall,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)]
      with r hr hrb hr'
  change 0 < r at hr
  have he := Real.coe_toNNReal r hr.le
  obtain ⟨_, hn, hm⟩ := (hc r.toNNReal (he.symm ▸ hr) (by rwa [he])).exact hne hr
  let n := ((coveringNumber r.toNNReal K).toNat : ℝ)
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hcost : n * r ^ b < 1 := by
    calc
      n * r ^ b = n * r ^ s * r ^ (b-s) := by
        rw [mul_assoc, ← Real.rpow_add hr, add_sub_cancel]
      _ ≤ C * r ^ (b-s) := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hr.le _)
      _ < 1 := hrb
  have hlog := Real.log_neg (mul_pos hn' (Real.rpow_pos_of_pos hr b)) hcost
  rw [Real.log_mul hn'.ne' (Real.rpow_pos_of_pos hr b).ne', Real.log_rpow hr] at hlog
  change Real.log n / (-Real.log r) < b
  exact (div_lt_iff₀ (neg_pos.mpr (Real.log_neg hr hr'))).mpr (by linarith)

theorem eventually_above (hne : K.Nonempty) (hu : Uniform K s)
    (hlower : ENNReal.ofReal a < lowerBox K) (ha : 0 ≤ a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), a < quotient K r := by
  obtain ⟨C, hc⟩ := hu
  have hn : ¬ Occasional K a := by
    intro ho
    exact hlower.not_ge (iInf_le_of_le a <| iInf_le_of_le ha <| iInf_le _ ho)
  unfold Occasional at hn
  push Not at hn
  obtain ⟨δ, hδ, hbad⟩ := hn 1
  filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min hδ zero_lt_one))]
      with r hr hr'
  change 0 < r at hr
  obtain ⟨hrδ, hr1⟩ := lt_min_iff.mp hr'
  have he := Real.coe_toNNReal r hr.le
  obtain ⟨heq, h1, _⟩ := (hc r.toNNReal (by rwa [he]) (by rwa [he])).exact hne hr
  let n := ((coveringNumber r.toNNReal K).toNat : ℝ)
  have hn' : 0 < n := zero_lt_one.trans_le h1
  have hcost : 1 < n * r ^ a := by
    by_contra! hm
    apply hbad r.toNNReal (by rwa [he]) (by rwa [he])
    exact ⟨_, heq.ge, by rwa [he]⟩
  have hlog := Real.log_pos hcost
  rw [Real.log_mul hn'.ne' (Real.rpow_pos_of_pos hr a).ne', Real.log_rpow hr] at hlog
  change a < Real.log n / (-Real.log r)
  exact (lt_div_iff₀ (neg_pos.mpr (Real.log_neg hr hr1))).mpr (by linarith)

theorem quotient_limit (hne : K.Nonempty) (hd : 0 ≤ d)
    (hlower : ENNReal.ofReal d ≤ lowerBox K) (hupper : upperBox K ≤ ENNReal.ofReal d) :
    Tendsto (quotient K) (𝓝[>] 0) (𝓝 d) := by
  have hstrict : ∀ b > d, upperBox K < ENNReal.ofReal b := fun _ hb =>
    hupper.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt hb)).mpr hb)
  obtain ⟨s, _, hu⟩ := uniform_below (show 0 < d + 1 by positivity)
    (hstrict (d+1) (by linarith))
  refine tendsto_order.mpr ⟨?_, fun b hb => eventually_below hne (hd.trans_lt hb) (hstrict b hb)⟩
  intro a ha
  by_cases ha' : 0 ≤ a
  · exact eventually_above hne hu
      (((ENNReal.ofReal_lt_ofReal_iff (ha'.trans_lt ha)).mpr ha).trans_le hlower) ha'
  obtain ⟨C, hc⟩ := hu
  filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)] with r hr hr'
  change 0 < r at hr
  have he := Real.coe_toNNReal r hr.le
  obtain ⟨_, h1, _⟩ := (hc r.toNNReal (by rwa [he]) (by rwa [he])).exact hne hr
  exact (lt_of_not_ge ha').trans_le
    (div_nonneg (Real.log_nonneg h1) (neg_nonneg.mpr (Real.log_neg hr hr').le))

end DistinctPressure.Pressure.Covers
