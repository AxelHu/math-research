import CutOverlaps.SiteTrials

/-! The cost of a rival is now an angular list bound. No
probability comparison or spatial flag needs to be assumed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Cells Decision TestGeometry Anchor

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {n m k l L q M : ℕ} {S : Set (Path A)} {c : ℕ → ℤ}
    {u a b γ β : ℝ} {z : I}

theorem read_visible (w : Draw p c k S m l β) (n M : ℕ) :
    s.visible n (m+l) (w.readings s.coding M n) := by
  obtain ⟨R,eq⟩ := s.grid_reading s.on_core 0 M
  refine ⟨R,w.flag n,w.flag_measurable n,?_⟩
  rw [eq]
  intro x y hy
  refine ⟨⟨?_,hy.1.2⟩,hy.2⟩
  change block n (m+l) y = block n (m+l) x
  rw [←shifted (m+l) n y,←shifted (m+l) n x]
  exact hy.1.1

def Listed (z : I) (L n : ℕ) (u a b γ : ℝ)
    (w : Draw p c k S m l β) (H : Fin q → Word A m) (M : ℕ) : Prop :=
  ∀ h : ℝ, period (L*n) < h → h ≤ tolerance (b*n) →
    ∀ x ∈ kept g z a n, ∃ e : Fin q → Children p l β,
      ∀ y ∈ (suffix A u n).atPoint x,
        h*tolerance (γ*n)/4 ≤ dist (multiply r.inner n y) (multiply r.inner n x) →
        dist (multiply r.inner n y) (multiply r.inner n x) ≤ h →
        ∃ i, w.ListedCells s.coding 0 M (block 0 n x) (H i)
          (e i) (block 0 n y) (tolerance (γ*n))

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem tests (hp : p.Positive) {w : Draw p c k S m l β} {H : Fin q → Word A m}
    (hit : Listed s p z L n u a b γ w H M) :
    Tests r z p L u a b γ β (w.copies hp n H) (fun _ => w.readings s.coding M n) := by
  intro h lo hi x retained
  obtain ⟨e,listed⟩ := hit h lo hi x retained
  let E (i : Fin q) := w.accept s.coding 0 M (block 0 n x) (H i) (e i)
  refine ⟨E,fun i => ⟨w.accept_measurable _ _ _ _ _ _,
    w.accept_visible _ _ _ _ _ _,w.true_site hp _ _ _ _ _⟩,?_⟩
  intro y same far near
  obtain ⟨i,price⟩ := listed y same far near
  exact ⟨i,w.false_site hp _ _ _ _ _ _ (tolerance_pos _).le price⟩

end CutOverlaps.Guarded
