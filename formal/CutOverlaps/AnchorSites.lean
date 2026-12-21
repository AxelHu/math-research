import CutOverlaps.AnchorReport

/-! Only point tests remain for the ordinary comparison. They
are needed for spelling cells with a fixed common suffix in a
band below the Lyapunov scale. There are no entropy assumptions
in this interface. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles Phase Cells Decision TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def Sites : Prop :=
  ∀ L : ℕ, 0 < L → ∀ l b : ℝ, 0 < l → l < 1 → s.lyapunov p < b →
    ∃ (m : ℕ) (a β t : ℝ) (q : ∀ n, Signal.Copies p.law (words A n) (Fin m))
      (O : ℕ → Fin m → Cells (Path A)),
    0 < a ∧ 0 < β ∧ 0 < t ∧ s.lyapunov p + t*(s.lyapunov p+1) < b ∧
    (∀ i, FamilyAC p.law (fun n => (q n).site i)) ∧
    ∀ᶠ n : ℕ in atTop, (∀ i, s.visible n (Signal.linearLevel t n) (O n i)) ∧
      ∀ P : Cells (Path A), (words A n).refines P → Terminal l n P → ∀ h : ℝ,
        period (L*n) < h → h ≤ tolerance (b*n) → Signal.Resolves P (multiply r.inner n) h →
          (q n).Checks (O n) P (multiply r.inner n)
            (h*tolerance (a*n)/4) β (tolerance (a*n))

include d in
theorem relative (moves : Avoid.Moving r.inner) (sites : Sites s p) :
    s.Relative p (s.projectionEntropy p) := by
  intro L hl η pos
  obtain ⟨l,b,R,pl,short,above,labels⟩ := start s d p moves pos
  obtain ⟨m,a,β,t,q,O,ha,hβ,ht,room,ac,ready⟩ := sites L hl l b pl short above
  refine ⟨m,a,β,b,t,q,O,R,ha,hβ,ht,room,ac,?_⟩
  filter_upwards [labels,ready] with n all checks
  obtain ⟨spelling,terminal,precision,price⟩ := all
  refine ⟨spelling,precision,price,checks.1,?_⟩
  intro P heard fine
  exact checks.2 P heard (fine.trans terminal)

include d in
theorem source (moves : Avoid.Moving r.inner) (sites : Sites s p) :
    Signal.Source r.inner p (s.projectionEntropy p) := by
  have live : I.Nonempty := ⟨_,(s.point (Classical.arbitrary _)).property⟩
  exact s.relative_source d live (Subset.refl _) p (relative s d p moves sites)

include d in
theorem ordinary (moves : Avoid.Moving r.inner) (sites : Sites s p) :
    OrdinaryReports r.inner p (s.projectionEntropy p) :=
  (source s d p moves sites).ordinary

end CutOverlaps.Anchor
