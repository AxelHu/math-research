import CutOverlaps.AngularInput
import CutOverlaps.TestBudget

/-! Reindex eventual angular samples by the size parameter N.
Unused small indices repeat a fixed valid experiment, so the
uniform mass bound holds for every member of the family. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Angles Avoid TestGeometry

variable {𝕜 A K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {p : Process A}
    {U R : ℕ} {d₁ : ℝ}

structure AngularSequence (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K)
    (e : Exponents d₁ (Fintype.card K)) (U R : ℕ) where
  cuts : ℕ → ℕ → ℤ
  k : ℕ
  events : ℕ → Set (Path A)
  κ : ℝ
  measurable : ∀ j, MeasurableSet (events j)
  positive : 0 < κ
  mass : ∀ j, κ ≤ (p.reference (cuts j) (k+1)).real (events j)
  T : ℕ
  samples : ∀ᶠ N : ℕ in atTop, ∃ l ≤ T*(U*N),
    ∃ q : DyadicDraw p s f (cuts N) k (events N) (R*N) l e (U*N), Tight s q.label (U*N)

theorem AngularInput.sequence (supply : AngularInput p s f)
    (e : Exponents d₁ (Fintype.card K)) (enlarge : 0 < U) (R : ℕ) :
    Nonempty (AngularSequence p s f e U R) := by
  obtain ⟨κ,positive,T,k,samples⟩ := supply e.δ e.loss
  obtain ⟨N₀,all⟩ := eventually_atTop.1 ((enlarging enlarge).eventually samples)
  let q (N : ℕ) (h : N₀ ≤ N) : AngularDraw p s f e.δ κ T k (R*N) (U*N) :=
    Classical.choice (all N h (R*N))
  let cuts (N : ℕ) := if h : N₀ ≤ N then (q N h).cuts else (q N₀ le_rfl).cuts
  let events (N : ℕ) := if h : N₀ ≤ N then (q N h).event else (q N₀ le_rfl).event
  refine ⟨⟨cuts,k,events,κ,?_,positive,?_,T,?_⟩⟩
  · intro N
    unfold events
    split
    · rename_i h
      exact (q N h).measurable
    exact (q N₀ le_rfl).measurable
  · intro N
    unfold cuts events
    split
    · rename_i h
      exact (q N h).mass
    exact (q N₀ le_rfl).mass
  filter_upwards [eventually_ge_atTop N₀] with N h
  have h' : N₀ ≤ N := h
  unfold cuts events
  rw [dif_pos h',dif_pos h']
  exact ⟨(q N h).l,(q N h).width,(q N h).dyadic e,(q N h).tight⟩

end CutOverlaps.Geometric
