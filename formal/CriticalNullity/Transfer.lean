import CriticalNullity.Weak

/-! Uniform transfer from limits of local measures. The family of profiles
at a scale need not be closed, countable, or nonempty. -/

open MeasureTheory Set Filter Topology
noncomputable section

namespace CriticalNullity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def Arrives (A : ℕ → Set (Profile X)) (z : Profile X) : Prop :=
  ∃ (n : ℕ → ℕ) (u : ℕ → Profile X), Tendsto n atTop atTop ∧
    (∀ j, u j ∈ A (n j)) ∧ Tendsto u atTop (𝓝 z)

variable [CompactSpace X]
variable {A : ℕ → Set (Profile X)} {M B C : ℝ}

/-- The unnormalised masses lie in a fixed bounded interval. -/
theorem uniform_limit (hm : ∀ n, ∀ z ∈ A n, z.1 ∈ Icc 0 M)
    {f : Profile X → ℝ} (hf : Continuous f)
    (hlim : ∀ z, Arrives A z → 0 < z.1 → f z ≤ B)
    (hz : ∀ z, z.1 = 0 → f z ≤ B) (hBC : B < C) :
    ∀ᶠ n in atTop, ∀ z ∈ A n, f z ≤ C := by
  by_contra bad
  have hn := frequently_atTop.mp (not_eventually.mp bad)
  have hx (j : ℕ) : ∃ n : ℕ, ∃ z ∈ A n, j ≤ n ∧ C < f z := by
    obtain ⟨n, hj, h⟩ := hn j
    push Not at h
    obtain ⟨z, hz', hc⟩ := h
    exact ⟨n, z, hz', hj, hc⟩
  choose n u hu hj hgt using hx
  have htop : Tendsto n atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hcompact : IsCompact (Icc 0 M ×ˢ (univ : Set (ProbabilityMeasure X))) :=
    isCompact_Icc.prod isCompact_univ
  have hmem (j : ℕ) : u j ∈ Icc 0 M ×ˢ (univ : Set (ProbabilityMeasure X)) :=
    ⟨hm _ _ (hu j), mem_univ _⟩
  obtain ⟨z, hzm, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hmem
  have arrived : Arrives A z :=
    ⟨n ∘ φ, u ∘ φ, htop.comp hφ.tendsto_atTop, fun j => hu (φ j), hconv⟩
  have hl : C ≤ f z := ge_of_tendsto' ((hf.tendsto z).comp hconv)
    fun j => (hgt (φ j)).le
  apply (not_le_of_gt hBC) (hl.trans _)
  rcases hzm.1.1.eq_or_lt with h0 | hpos
  · exact hz z h0.symm
  · exact hlim z arrived hpos

/-- For each fixed L the same bound C eventually holds for the average
of the exponential, with C independent of L. -/
theorem transfer_average (K : ℕ → C(X × X, ℝ)) (c : ℝ)
    (hm : ∀ n, ∀ z ∈ A n, z.1 ∈ Icc 0 M)
    (hlim : ∀ z, Arrives A z → 0 < z.1 → ∀ L, average (K L) c z ≤ B)
    (h1 : 1 ≤ B) (hBC : B < C) :
    ∀ L, ∀ᶠ n in atTop, ∀ z ∈ A n, average (K L) c z ≤ C := by
  intro L
  exact uniform_limit hm (continuous_average _ c)
    (fun z h hp => hlim z h hp L)
    (fun z hz => (average_zero _ c z hz).le.trans h1) hBC

theorem transfer_at_anchor (K : ℕ → C(X × X, ℝ)) (x : X)
    (hm : ∀ n, ∀ z ∈ A n, z.1 ∈ Icc 0 M)
    (hlim : ∀ z, Arrives A z → 0 < z.1 → ∀ L, potential (K L) z x ≤ B)
    (h0 : 0 ≤ B) (hBC : B < C) :
    ∀ L, ∀ᶠ n in atTop, ∀ z ∈ A n, potential (K L) z x ≤ C := by
  intro L
  have hc : Continuous (fun z : Profile X => potential (K L) z x) :=
    (continuous_potential (K L)).comp (continuous_id.prodMk continuous_const)
  exact uniform_limit hm hc (fun z h hp => hlim z h hp L)
    (fun z hz => by simpa only [potential, hz, zero_mul] using h0) hBC

end CriticalNullity
