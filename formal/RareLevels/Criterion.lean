import RareLevels.Escape

/-! The subsequence step in the additivity theorem. Here f is the
scaled joint gain minus R and d is one minus the largest rare weight.
The input consists of the uniform transition estimate and the two
bounded-scale conclusions of the sandwich. -/

noncomputable section
namespace RareLevels
open Filter Topology

variable {W : Type*} [TopologicalSpace W] [FirstCountableTopology W]
variable {K : Set W} {w : ℕ → W} {d : W → ℝ}
variable {R f : ℕ → ℝ} {c C : ℝ}

theorem criterion
    (hk : IsCompact K) (hw : ∀ n, w n ∈ K)
    (hd : ContinuousOn d K) (hd' : ∀ x ∈ K, d x ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 < c) (hr : ∀ n, c ≤ R n) (hf : ∀ n, |f n| ≤ C)
    (hvertex : ∀ (u : ℕ → ℕ) (B : ℝ) (x : W), StrictMono u →
      (∀ n, R (u n) ≤ B) → x ∈ K → Tendsto (w ∘ u) atTop (𝓝 x) →
      d x = 0 → Tendsto (f ∘ u) atTop (𝓝 0))
    (hgap : ∀ (u : ℕ → ℕ) (B : ℝ) (x : W), StrictMono u →
      (∀ n, R (u n) ≤ B) → x ∈ K → Tendsto (w ∘ u) atTop (𝓝 x) →
      0 < d x → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η ≤ f (u n)) :
    Tendsto (fun n => f n/R n) atTop (𝓝 0) ↔
      Tendsto (fun n => d (w n)/R n) atTop (𝓝 0) := by
  have hx (n : ℕ) : |d (w n)| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hd' _ (hw n)
    rwa [abs_of_nonneg h₁]
  have he {u : ℕ → ℕ} {x : W} (hx : x ∈ K)
      (h : Tendsto (w ∘ u) atTop (𝓝 x)) :
      Tendsto ((d ∘ w) ∘ u) atTop (𝓝 (d x)) :=
    (hd x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ h (.of_forall fun n => hw (u n)))
  constructor
  · intro ht
    by_contra hn
    obtain ⟨u,hu,B,η,hη,hB,ha⟩ :=
      bounded_obstruction (f := d ∘ w) hc hr hx hn
    obtain ⟨x,hx',v,hv,ht'⟩ :=
      hk.tendsto_subseq (x := w ∘ u) (fun n => hw (u n))
    have ht₁ : Tendsto (w ∘ (u ∘ v)) atTop (𝓝 x) := ht'
    have hp : 0 < d x := by
      rcases (hd' x hx').1.eq_or_lt with h|h
      · have h₀ := he hx' ht₁
        rw [← h] at h₀
        exact (incompatible hη (.of_forall fun n => ha (v n)) h₀).elim
      · exact h
    have hb (n : ℕ) : R ((u ∘ v) n) ≤ B := hB (v n)
    obtain ⟨δ,hδ,hg⟩ := hgap _ _ _ (hu.comp hv) hb hx' ht₁ hp
    exact incompatible hδ (hg.mono fun n h => h.trans (le_abs_self _))
      (bounded_recovery hc hr ht (hu.comp hv) hb)
  · intro ht
    by_contra hn
    obtain ⟨u,hu,B,η,hη,hB,ha⟩ := bounded_obstruction hc hr hf hn
    obtain ⟨x,hx',v,hv,ht'⟩ :=
      hk.tendsto_subseq (x := w ∘ u) (fun n => hw (u n))
    have ht₁ : Tendsto (w ∘ (u ∘ v)) atTop (𝓝 x) := ht'
    have hb (n : ℕ) : R ((u ∘ v) n) ≤ B := hB (v n)
    have h₀ := bounded_recovery (f := d ∘ w) hc hr ht (hu.comp hv) hb
    have heq := tendsto_nhds_unique (he hx' ht₁) h₀
    exact incompatible hη (.of_forall fun n => ha (v n))
      (hvertex _ _ _ (hu.comp hv) hb hx' ht₁ heq)

end RareLevels
