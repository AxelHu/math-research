import HolomorphicOverlaps.PlaneMotion

/-!
# Complex displacements and real time

The phase need not converge on the original sequence. A single
subsequence works on every compact set and for both directions.
No assumption about a distinguished real axis is made.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Metric Topology Function

structure ComplexMotion {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ)
    (p q : ℕ → List ι) (U V : MapSeq) (T : ℕ → ℂ) : Prop where
  words : WordRatios φ p q U V Ω
  forward : Tangent Ω U T (fun _ => 1)
  backward : Tangent Ω V (fun j => -T j) (fun _ => 1)
  left : LocalInverse Ω V U
  right : LocalInverse Ω U V

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
  {U V : MapSeq} {T D : ℕ → ℂ} {a : ℕ → ℕ} {u : ℂ}

lemma retime (h : Tangent Ω U T (fun _ => 1)) (ho : IsOpen Ω)
    (ha : Tendsto a atTop atTop) (hd : Tendsto D atTop (𝓝 0))
    (hn : ∀ᶠ j in atTop, D j ≠ 0)
    (hp : Tendsto (fun j => T (a j) / D j) atTop (𝓝 u)) :
    Tangent Ω (U ∘ a) D (fun _ => u) := by
  refine ⟨hd, hn, fun K hc hk => ha.eventually (h.analytic K hc hk), ?_⟩
  apply localLimit_of_joint ho analyticOnNhd_const
  intro x hx
  have ht : Tendsto Prod.fst (moving x) atTop := tendsto_fst
  have he : Tendsto (fun p : ℕ × ℂ => (a p.1, p.2)) (moving x) (moving x) :=
    (ha.comp ht).prodMk tendsto_snd
  have hh := (((h.normalized ho).joint ho hx).comp he).mul (hp.comp ht)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [(ha.comp ht).eventually h.nonzero, ht.eventually hn] with z hz hd'
  change T (a z.1) ≠ 0 at hz
  simp only [comp_apply, velocity]
  field_simp

theorem ComplexMotion.real_time (h : ComplexMotion Ω φ p q U V T) (ho : IsOpen Ω) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ a : ℕ → ℕ, StrictMono a ∧
      Infinitesimal Ω φ (p ∘ a) (q ∘ a) (U ∘ a) (V ∘ a)
        (fun j => (‖T (a j)‖ : ℂ)) (fun _ => u) := by
  have hs : ∀ᶠ j in atTop, T j / (‖T j‖ : ℂ) ∈ sphere (0 : ℂ) 1 := by
    filter_upwards [h.forward.nonzero] with j hj
    rw [mem_sphere, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hj).ne']
  obtain ⟨u, hu, a, ha, hp⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq'
    (x := fun j => T j / (‖T j‖ : ℂ)) hs.frequently
  rw [mem_sphere, dist_zero_right] at hu
  have ht := ha.tendsto_atTop
  let D := fun j => (‖T (a j)‖ : ℂ)
  have hd : Tendsto D atTop (𝓝 0) := by
    simpa [D, comp_def] using (h.forward.small.comp ht).norm.ofReal
  have hn : ∀ᶠ j in atTop, D j ≠ 0 :=
    (ht.eventually h.forward.nonzero).mono fun _ hj =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj)
  have hf := retime h.forward ho ht hd hn hp
  have hb : Tangent Ω (V ∘ a) (fun j => -D j) (fun _ => u) := by
    apply retime h.backward ho ht
    · simpa using hd.neg
    · exact hn.mono fun _ hj => neg_ne_zero.mpr hj
    · simpa only [neg_div_neg_eq] using hp
  refine ⟨u, hu, a, ha, ⟨fun j => h.words.length (a j),
    fun K hc hk => ht.eventually (h.words.equations K hc hk)⟩, hd,
    hn.mono fun _ hj => ⟨hj, rfl⟩, ?_, hf.first, hb.first⟩
  intro K hc hk
  filter_upwards [hf.analytic _ hc hk, hb.analytic _ hc hk, ht.eventually (h.left _ hc hk),
    ht.eventually (h.right _ hc hk)] with j hj hk' h₁ h₂
  exact ⟨hj, hk', h₁, h₂⟩

theorem Chart.complex_quadratic {f : List ι} {μ : ℂ} (h : Chart Ω φ f μ)
    (hi : ∀ i, InjOn (φ i) Ω) (hm : ComplexMotion Ω φ p q U V T) (a b c : ℂ) :
    Available Ω φ (quadratic a b c) := by
  obtain ⟨u, hu, _, _, ht⟩ := hm.real_time h.domain
  exact h.from_translation hi (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) ht a b c

end HolomorphicOverlaps
