import SharpCritical.Tubes

/-! Transferring the local bound to all projections by small copies. Owing to
the uniformity in the centre, the copies may translate and rotate differently
at every return. The small copies and their mass estimates are geometric inputs. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace X]
  {P : Measure X} [IsFiniteMeasure P] {E : Set X}
  {ι : Type*} {J : ι → X → U} {A : X → X →L[ℝ] U} {x : X}
  {D C : ℝ} {r : ℕ}

/-- A single geometric copy with a lower mass estimate and controlled alignment. -/
def CopyAt (P : Measure X) (E : Set X) (J : X → U) (A : X →L[ℝ] U)
    (D : ℝ) (x : X) (c L δ h : ℝ) : Prop :=
  ∃ (T : X → X) (M : U → U),
    (∀ B ⊆ E, IsCompact B → c * P.real B * h ^ D ≤ P.real (T '' B)) ∧
    (∀ z ∈ E, T z ∈ closedBall x h ∧ dist (A (T z - x)) (M (J z)) ≤ δ * h) ∧
    ∀ u v, dist (M u) (M v) ≤ L * h * dist u v

/-- At arbitrarily small scales a copy of E returns near x. After taking the
horizontal derivative, it agrees to relative accuracy δ with a Lipschitz
function of the chosen projection. The constants are uniform in the projection. -/
def Returns (P : Measure X) (E : Set X) (J : ι → X → U) (A : X → X →L[ℝ] U)
    (D : ℝ) (x : X) : Prop :=
  ∃ c L : ℝ, 0 < c ∧ 0 ≤ L ∧ ∀ i (δ : ℝ), 0 < δ →
    ∃ᶠ h in 𝓝[>] (0 : ℝ), CopyAt P E (J i) (A x) D x c L δ h

/-- Every projection in the family has a common upper ball bound on E. -/
def ProjectionBound (P : Measure X) (E : Set X) (J : ι → X → U) (r : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i b (δ : ℝ), 0 < δ →
    P.real (E ∩ J i ⁻¹' closedBall b δ) ≤ K * δ ^ r

theorem projection_bound (hE : IsCompact E) (hJ : ∀ i, Continuous (J i))
    (hret : Returns P E J A D x) (hc : 0 < C) (ht : LocalTubes P A D r C x) :
    ProjectionBound P E J r := by
  obtain ⟨c, L, hcp, hLp, hR⟩ := hret
  refine ⟨C * (1 + L) ^ r / c, by positivity, ?_⟩
  intro i b δ hδ
  let B := E ∩ J i ⁻¹' closedBall b δ
  have hB : IsCompact B := hE.inter_right (isClosed_closedBall.preimage (hJ i))
  have hBE : B ⊆ E := inter_subset_left
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hf := (hR i δ hδ).and_eventually
    ((ht ((1 + L) * δ) (by positivity)).and hpos)
  obtain ⟨h, ⟨T, M, hmass, herr, hLip⟩, htube, hh⟩ := hf.exists
  have hs : T '' B ⊆ tube x (A x) h ((1 + L) * δ) (M b) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := herr z (hBE hz)
    refine ⟨h1, mem_closedBall.mpr ?_⟩
    have hzb : dist (J i z) b ≤ δ := mem_closedBall.mp hz.2
    calc
      dist (A x (T z - x)) (M b) ≤
          dist (A x (T z - x)) (M (J i z)) + dist (M (J i z)) (M b) :=
        dist_triangle _ _ _
      _ ≤ δ * h + L * h * δ := add_le_add h2 ((hLip _ _).trans
        (mul_le_mul_of_nonneg_left hzb (mul_nonneg hLp hh.le)))
      _ = (1 + L) * δ * h := by ring
  have hbound := (hmass B hBE hB).trans ((measureReal_mono hs).trans (htube (M b)))
  have hcanc := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hh D)).mp hbound
  rw [mul_pow, ← mul_assoc] at hcanc
  rw [div_mul_eq_mul_div, le_div_iff₀' hcp]
  exact hcanc

omit [NormedSpace ℝ X] [NormedAddCommGroup X] [NormedSpace ℝ U] [IsFiniteMeasure P] in
/-- Tubes carrying at least a smaller power at arbitrarily small widths cannot
obey the uniform projection estimate. The offending directions may vary. -/
theorem obstruction {t a : ℝ} (ha : 0 < a) (ht : t < r)
    (hbad : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i b,
        a * δ ^ t ≤ P.real (E ∩ J i ⁻¹' closedBall b δ)) :
    ¬ ProjectionBound P E J r := by
  rintro ⟨K, _, hK⟩
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr := hid.rpow_const (p := (r : ℝ) - t) (Or.inr (sub_pos.mpr ht).le)
  have hlim := hr.const_mul K
  rw [Real.zero_rpow (sub_pos.mpr ht).ne', mul_zero] at hlim
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, ⟨i, b, hb⟩, hlt, hδ⟩ :=
    (hbad.and_eventually ((hlim.eventually_lt_const ha).and hpos)).exists
  change K * δ ^ ((r : ℝ) - t) < a at hlt
  rw [Real.rpow_sub hδ, Real.rpow_natCast, ← mul_div_assoc,
    div_lt_iff₀ (Real.rpow_pos_of_pos hδ t)] at hlt
  exact hlt.not_ge (hb.trans (hK i b δ hδ))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
  [P.InnerRegularCompactLTTop] {m : Measure Y} [IsFiniteMeasureOnCompacts m]
  {K : Set X} {F : X → Y} {L : X → U} {L₀ V₀ : ℝ}

/-- Combining the local volume estimate with small returning copies. This
applies on each compact patch of a fixed rank stratum. -/
theorem null_image (hK : IsCompact K) (hF : Measurable F) (hc : ContinuousOn F K)
    (hac : m.restrict (F '' K) ≪ (P.restrict K).map F)
    (hd : ∀ x ∈ K, HasFDerivAt L (A x) x)
    (hball : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), P.real (closedBall x h) ≤ L₀ * h ^ D)
    (hhor : HorizontalBound m K F L V₀ D r) (hl : 0 < L₀) (hv : 0 ≤ V₀)
    (hE : IsCompact E) (hJ : ∀ i, Continuous (J i))
    (hret : ∀ᵐ x ∂P, x ∈ K → Returns P E J A D x)
    {t a : ℝ} (ha : 0 < a) (ht : t < r)
    (hbad : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i b,
        a * δ ^ t ≤ P.real (E ∩ J i ⁻¹' closedBall b δ)) :
    m (F '' K) = 0 := by
  by_contra hne
  obtain ⟨S, hSK, _, hSP, C, hC, hT⟩ :=
    local_tube_bound hK hF hc hac (pos_of_ne_zero hne) hd hball hhor hl hv
  apply hSP.ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hT, hret] with x hx hx'
  intro hxs
  exact obstruction ha ht hbad (projection_bound hE hJ (hx' (hSK hxs)) hC (hx hxs))

end SharpCritical
