import ConditionalPowers.OriginalReturnMesh

/-! At fine dyadic meshes the upper box condition supplies genuine
minimizing covers. The logarithmic growth of the least cardinality
has an ordinary limit whenever the upper exponent agrees with the
Hausdorff dimension. -/

noncomputable section
open Set Real Metric MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace ConditionalPowers.OriginalReturnInformation
open BoxProducts

variable {Y : Type} [MetricSpace Y] {s : Set Y} {d : ℝ≥0}

theorem mesh_power (m : ℕ) (v : ℝ) :
    radius m ^ (-v) = ENNReal.ofReal (exp ((m*log 2)*v)) := by
  rw [radius_eq,ENNReal.ofReal_rpow_of_pos (exp_pos _),←exp_mul,neg_mul_neg]

theorem mesh_control (bound : coversAtMost s d) {v : ℝ} (hv : d < v) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, meshCover s m (meshCount s m) ∧
      log (meshCount s m) ≤ C + (m*log 2)*v := by
  obtain ⟨c,hc⟩ := bound v hv
  let B := max (c : ℝ) 1
  have b : 1 ≤ B := le_max_right _ _
  have pos := zero_lt_one.trans_le b
  refine ⟨log B,?_⟩
  filter_upwards [hc] with m hm
  obtain ⟨n,A,cover,diam,hn⟩ := hm
  have witness : n ∈ {j | meshCover s m j} := ⟨A,cover,diam⟩
  have hmin : meshCount s m ≤ n := Nat.sInf_le witness
  refine ⟨Nat.sInf_mem ⟨n,witness⟩,?_⟩
  rw [mesh_power] at hn
  have j : (meshCount s m : ℝ) ≤ B * exp ((m*log 2)*v) := by
    have h := ENNReal.toReal_mono (by finiteness) hn
    rw [ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (exp_pos _).le] at h
    exact le_trans (by exact_mod_cast hmin)
      (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
  rcases (Nat.cast_nonneg (α := ℝ) (meshCount s m)).eq_or_lt with hz|hp
  · rw [←hz,log_zero]
    have hv' := d.coe_nonneg.trans hv.le
    exact add_nonneg (log_nonneg b) (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num : (1:ℝ)<2)).le) hv')
  · simpa only [log_mul pos.ne' (exp_pos _).ne',log_exp] using log_le_log hp j

theorem mesh_limit [MeasurableSpace Y] [BorelSpace Y] (bound : coversAtMost s d)
    (dim : (d : ℝ≥0∞) ≤ dimH s) :
    Tendsto (fun m : ℕ => log (meshCount s m) / (m*log 2)) atTop (𝓝 (d : ℝ)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro u hu
    by_cases neg : u < 0
    · refine Eventually.of_forall fun m => neg.trans_le (div_nonneg ?_ (by positivity))
      rcases Nat.eq_zero_or_pos (meshCount s m) with hz|hp
      · simp [hz]
      exact log_nonneg (by exact_mod_cast hp)
    obtain ⟨v,hv,hv'⟩ := exists_between hu
    let q : ℝ≥0 := ⟨v,(le_of_not_gt neg).trans hv.le⟩
    have hq : (q : ℝ≥0∞) < dimH s :=
      (ENNReal.coe_lt_coe.mpr (show q < d from hv')).trans_le dim
    obtain ⟨C,hC⟩ := mesh_control bound (lt_add_one (d : ℝ))
    filter_upwards [mesh_floor hq,hC,eventually_gt_atTop 0] with m h h' hm
    have j := h _ h'.1
    rw [mesh_power] at j
    have low := ENNReal.toReal_mono (by finiteness) j
    rw [ENNReal.toReal_natCast,ENNReal.toReal_ofReal (exp_pos _).le] at low
    have l := log_le_log (exp_pos _) low
    rw [log_exp] at l
    apply (lt_div_iff₀ (by positivity : 0 < (m : ℝ)*log 2)).mpr
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hv (by positivity)).trans_le l
  · intro u hu
    obtain ⟨v,hv,hv'⟩ := exists_between hu
    obtain ⟨C,hC⟩ := mesh_control bound hv
    have p : 0 < log 2*(u-v) := mul_pos h2 (sub_pos.mpr hv')
    filter_upwards [hC,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (C/(log 2*(u-v))))] with m h hm size
    apply (div_lt_iff₀ (by positivity : 0 < (m : ℝ)*log 2)).mpr
    linarith only [h.2,(div_lt_iff₀ p).mp size]

end ConditionalPowers.OriginalReturnInformation
