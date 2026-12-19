import JointCap.GridEntropyBound

/-! From a strict uniform growth criterion to an attained common minimum.
No continuity of the individual upper or lower rates is required. -/

noncomputable section

open Real Filter Topology

namespace JointCap

variable {ι : Type*} {K : Set ι} {f : ι → ℝ → ℝ} {B : ℝ}

def upperEntropyRate (g : ℝ → ℝ) : EReal :=
  limsup (fun n : ℝ => ((g n / n : ℝ) : EReal)) atTop

def lowerEntropyRate (g : ℝ → ℝ) : EReal :=
  liminf (fun n : ℝ => ((g n / n : ℝ) : EReal)) atTop

def infEntropyRate (K : Set ι) (f : ι → ℝ → ℝ) (n : ℝ) : ℝ :=
  sInf ((fun i => f i n / n) '' K)

def UniformSurplus (K : Set ι) (f : ι → ℝ → ℝ) : Prop :=
  ∀ v : ℝ, 0 ≤ v → (∀ i ∈ K, (v : EReal) < upperEntropyRate (f i)) →
    ∃ w > v, ∃ C : ℝ, ∀ i ∈ K, ∀ n : ℝ, 0 < n → w * n - C ≤ f i n

theorem lowerEntropyRate_le_upper (g : ℝ → ℝ) : lowerEntropyRate g ≤ upperEntropyRate g := by
  unfold lowerEntropyRate upperEntropyRate
  exact liminf_le_limsup

theorem UniformSurplus.eventually (h : UniformSurplus K f)
    (h0 : ∀ i ∈ K, ∀ n : ℝ, 0 < n → 0 ≤ f i n)
    {v : ℝ} (hd : ∀ i ∈ K, (v : EReal) < upperEntropyRate (f i)) :
    ∀ᶠ n : ℝ in atTop, ∀ i ∈ K, v ≤ f i n / n := by
  rcases le_total v 0 with hv | hv
  · filter_upwards [eventually_gt_atTop 0] with n hn i hi
    exact hv.trans (div_nonneg (h0 i hi n hn) hn.le)
  obtain ⟨w, hw, C, hC⟩ := h v hv hd
  filter_upwards [eventually_gt_atTop 0,
    (entropyGap_rate C).eventually (gt_mem_nhds (sub_pos.mpr hw))] with n hn hs i hi
  have he := (div_lt_iff₀ hn).mp hs
  exact (le_div_iff₀ hn).mpr (by linarith only [he, hC i hi n hn])

/-- A real minimum with both limits, including the lower envelope of the
rates at a running time. -/
theorem minimum_of_uniform_surplus (f : ι → ℝ → ℝ) (hne : K.Nonempty)
    (h0 : ∀ i ∈ K, ∀ n : ℝ, 0 < n → 0 ≤ f i n)
    (hB : ∀ i ∈ K, upperEntropyRate (f i) ≤ (B : EReal))
    (hs : UniformSurplus K f) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ B ∧ ∃ i ∈ K,
      upperEntropyRate (f i) = d ∧ lowerEntropyRate (f i) = d ∧
      (∀ j ∈ K, (d : EReal) ≤ lowerEntropyRate (f j)) ∧
      Tendsto (fun n : ℝ => f i n / n) atTop (𝓝 d) ∧
      Tendsto (infEntropyRate K f) atTop (𝓝 d) := by
  let m : EReal := ⨅ i ∈ K, upperEntropyRate (f i)
  have hm (i : ι) (hi : i ∈ K) : m ≤ upperEntropyRate (f i) :=
    iInf₂_le i hi
  have hnonneg : ((0 : ℝ) : EReal) ≤ m := by
    refine le_iInf₂ fun i hi => le_trans ?_ (lowerEntropyRate_le_upper (f i))
    apply liminf_of_linear_bound (f := f i) 0
    intro n hn
    rw [zero_mul, sub_zero]
    exact h0 i hi n hn
  obtain ⟨a, ha⟩ := hne
  have hbound := (hm a ha).trans (hB a ha)
  let d := m.toReal
  have he : (d : EReal) = m :=
    EReal.coe_toReal (hbound.trans_lt (EReal.coe_lt_top B)).ne
      ((EReal.bot_lt_coe 0).trans_le hnonneg).ne'
  have hd₀ := EReal.coe_le_coe_iff.mp (hnonneg.trans_eq he.symm)
  have hd (i : ι) (hi : i ∈ K) : (d : EReal) ≤ upperEntropyRate (f i) :=
    he.trans_le (hm i hi)
  have hatt : ∃ i ∈ K, upperEntropyRate (f i) = d := by
    by_contra! h
    obtain ⟨w, hw, C, hC⟩ := hs d hd₀ (fun i hi => (hd i hi).lt_of_ne (h i hi).symm)
    have hl : (w : EReal) ≤ m := by
      refine le_iInf₂ fun i hi => le_trans ?_ (lowerEntropyRate_le_upper (f i))
      exact liminf_of_linear_bound C (hC i hi)
    exact hw.not_ge (EReal.coe_le_coe_iff.mp (hl.trans_eq he.symm))
  obtain ⟨i, hi, hi'⟩ := hatt
  have hrate (v : ℝ) (hv : v < d) : ∀ᶠ n : ℝ in atTop, ∀ j ∈ K, v ≤ f j n / n :=
    hs.eventually h0 (fun j hj => (EReal.coe_lt_coe_iff.mpr hv).trans_le (hd j hj))
  have hlo (j : ι) (hj : j ∈ K) : (d : EReal) ≤ lowerEntropyRate (f j) := by
    by_contra! hl
    obtain ⟨v, hv, hv'⟩ := EReal.exists_between_coe_real hl
    apply hv.not_ge
    unfold lowerEntropyRate
    exact le_liminf_of_le (h := (hrate v (EReal.coe_lt_coe_iff.mp hv')).mono
      fun _ h => EReal.coe_le_coe_iff.mpr (h j hj))
  have hup (v : ℝ) (hv : d < v) : ∀ᶠ n : ℝ in atTop, f i n / n < v := by
    have hl := hi'.trans_lt (EReal.coe_lt_coe_iff.mpr hv)
    unfold upperEntropyRate at hl
    exact (eventually_lt_of_limsup_lt hl).mono fun _ h => EReal.coe_lt_coe_iff.mp h
  refine ⟨d, hd₀, EReal.coe_le_coe_iff.mp (he.trans_le hbound), i, hi, hi',
    le_antisymm ((lowerEntropyRate_le_upper _).trans_eq hi') (hlo i hi), hlo, ?_, ?_⟩
  · refine tendsto_order.mpr ⟨?_, hup⟩
    intro v hv
    obtain ⟨w, hw, hw'⟩ := exists_between hv
    exact (hrate w hw').mono fun _ h => hw.trans_le (h i hi)
  · refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨w, hw, hw'⟩ := exists_between hv
      filter_upwards [hrate w hw'] with n hn
      apply hw.trans_le
      refine le_csInf (Set.Nonempty.image _ ⟨i, hi⟩) ?_
      rintro _ ⟨j, hj, rfl⟩
      exact hn j hj
    · intro v hv
      filter_upwards [eventually_gt_atTop 0, hup v hv] with n hn hlt
      apply lt_of_le_of_lt _ hlt
      refine csInf_le ⟨0, ?_⟩ ⟨i, hi, rfl⟩
      rintro _ ⟨j, hj, rfl⟩
      exact div_nonneg (h0 j hj n hn) hn.le

end JointCap
