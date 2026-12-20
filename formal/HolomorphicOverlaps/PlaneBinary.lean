import HolomorphicOverlaps.PlaneAnchor

/-!
# Two separated short branches from a single moved point

Both branches end with the same linear power. One of them has an extra
inner letter, so the two branch lengths need not agree. Whichever
binary composition is chosen will be appended to both target words.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

structure Selection {ι : Type*} (Ω K : Set ℂ) (φ : ι → ℂ → ℂ)
    (v : Bool → List ι) (r σ d : ℝ) : Prop where
  radius : 0 < r
  room : closedBall 0 (64 * r) ⊆ Ω
  separated : Separated (word φ ∘ v) (patch K r) σ d
  letters : ∀ i z, z ∈ K → σ ≤ ‖deriv (φ i) z‖
  blocks : ∀ i z, z ∈ K → σ ≤ ‖deriv (word φ (v i)) z‖

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ : ℂ} {r σ d : ℝ} {v : Bool → List ι}

lemma Anchor.bounds (hk : Anchor Ω K φ) {F : ℂ → ℂ} (h : Regular Ω F) (hi : InjOn F Ω) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, LowerOn K F s ∧ ∀ z ∈ K, s ≤ ‖deriv F z‖ := by
  have ha := h.analytic.mono hk.inside
  have hn : K.Nonempty := ⟨0, hk.zero⟩
  obtain ⟨a, ha', hl⟩ := compact_lower hk.compact hn ha (hi.mono hk.inside)
    (fun z hz => h.noncritical z (hk.inside hz))
  obtain ⟨x, hx, he⟩ := hk.compact.exists_isMinOn hn ha.deriv.continuousOn.norm
  have hp := norm_pos_iff.mpr (h.noncritical x (hk.inside hx))
  filter_upwards [Ioo_mem_nhdsGT ha', Ioo_mem_nhdsGT hp] with s hs hs'
  exact ⟨fun z hz u hu => (mul_le_mul_of_nonneg_right hs.2.le
    (norm_nonneg _)).trans (hl _ hz _ hu), fun _ hz => hs'.2.le.trans (he hz)⟩

theorem Chart.selection [Finite ι] (h : Chart Ω φ f μ) (hk : Anchor Ω K φ)
    (hi : ∀ i, InjOn (φ i) Ω) :
    ∃ v r σ d, Selection Ω K φ v r σ d := by
  obtain ⟨r, j, hr, hr', hj⟩ := h.anchor_radius
  obtain ⟨M, _, hM⟩ := hk.compact.isBounded.exists_pos_norm_le
  have ht : Tendsto (fun k : ℕ => ‖μ^k‖ * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.shrink).norm.mul_const M
  obtain ⟨k, hk'⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  obtain ⟨w, hw⟩ := h.iterated k
  let v : Bool → List ι := fun i => if i then j :: w else w
  have ha := eventually_all.mpr (fun i => hk.bounds (h.letters i) (hi i))
  have hb := eventually_all.mpr (fun i =>
    hk.bounds (h.regular (v i)) (word_injective h.letters hi (v i)))
  obtain ⟨s, h₁, h₂, hs, hs'⟩ :=
    (ha.and (hb.and (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1
      from Ioo_mem_nhdsGT one_pos))).exists
  have hμ := norm_pos_iff.mpr (pow_ne_zero k h.nonzero)
  have hsmall (x : ℂ) (hx : x ∈ K) : ‖word φ w x‖ ≤ r := by
    rw [hw x (hk.inside hx), norm_mul]
    exact (mul_le_mul_of_nonneg_left (hM x hx) hμ.le).trans (le_of_lt hk')
  have hgap (x : ℂ) (hx : x ∈ patch K r) (y : ℂ) (hy : y ∈ patch K r) :
      ‖μ^k‖ * r ≤ dist (word φ w x) (word φ (j :: w) y) := by
    rw [word, Function.comp_apply, hw _ (hk.inside hx.1),
      hw _ (hk.inside (hk.invariant j hy.1)), dist_comm, dist_eq_norm, ← mul_sub, norm_mul]
    apply mul_le_mul_of_nonneg_left _ hμ.le
    linarith [hj y hy.2, mem_closedBall_zero_iff.mp hx.2, norm_sub_norm_le (φ j y) x]
  refine ⟨v, r, s, ‖μ^k‖ * r, hr, hr', ⟨hk.zero_patch hr, ?_, ?_, ?_, hs, hs'.le,
    mul_pos hμ hr⟩, fun i => (h₁ i).2, fun i => (h₂ i).2⟩
  · intro i z hz
    refine ⟨word_maps hk.invariant (v i) hz.1, mem_closedBall_zero_iff.mpr ?_⟩
    cases i
    · exact hsmall z hz.1
    · exact hsmall _ (hk.invariant j hz.1)
  · intro i x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact (h₂ i).1 x hx.1 y hy.1
  · intro i i' hne x hx y hy
    cases i <;> cases i'
    · exact (hne rfl).elim
    · exact hgap x hx y hy
    · rw [dist_comm]
      exact hgap y hy x hx
    · exact (hne rfl).elim

end HolomorphicOverlaps
