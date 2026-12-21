import CutOverlaps.GuardWindow

/-! Restrict geometric tests to proposals whose derivative
does not decay too quickly. All remaining proposals are
handled by a literal exceptional label of sublinear cost. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Cells Decision TestGeometry Anchor

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def Sites (z : I) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ l a b : ℝ, 0 < l → l < 1 → s.lyapunov p < a → a < b →
    ∃ (m : ℕ) (γ β t : ℝ) (q : ∀ n, Signal.Copies p.law (words A n) (Fin m))
      (O : ℕ → Fin m → Cells (Path A)),
    0 < γ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < t ∧ s.lyapunov p + t*(s.lyapunov p+1) < b ∧
    (∀ i, FamilyAC p.law (fun n => (q n).site i)) ∧
    ∀ᶠ n : ℕ in atTop, (∀ i, s.visible n (Signal.linearLevel t n) (O n i)) ∧
      Tests r z p L l a b γ β (q n) (O n)

include d in
theorem relative (moves : Avoid.Moving r.inner) {z : I} (sites : Guarded.Sites s p z) :
    s.Relative p (s.projectionEntropy p) := by
  intro L hl η pos
  obtain ⟨l,b,R,pl,short,above,labels⟩ := Anchor.start s d p moves (half_pos pos)
  obtain ⟨a,ha,ab⟩ := exists_between above
  obtain ⟨m,γ,β,t,q,O,hγ,hβ,cap,ht,room,ac,ready⟩ :=
    sites L hl l a b pl short ha ab
  refine ⟨m,γ,β,b,t,q,O,fun n => (R n).pair (literal g z a n),hγ,hβ,ht,room,ac,?_⟩
  filter_upwards [labels,ready,cheap s d p z ha (half_pos pos)] with n all checks extra
  obtain ⟨spelling,terminal,precision,price⟩ := all
  have h := (R n).fst (literal g z a n)
  refine ⟨spelling.pair (Signal.records (indexed (stable g z a n))),
    fun x y hy => precision x y hy.1,?_,checks.1,
    stages p checks.2 cap (h.trans terminal) (snd _ _)⟩
  refine (entropy_two p (show ((R n).pair (literal g z a n)).refines _
    from fun _ => Subset.rfl)).trans ((add_le_add price extra).trans ?_)
  exact le_of_eq (by ring)

include d in
theorem source (moves : Avoid.Moving r.inner) {z : I} (sites : Guarded.Sites s p z) :
    Signal.Source r.inner p (s.projectionEntropy p) := by
  have live : I.Nonempty := ⟨_,z.property⟩
  exact s.relative_source d live (Subset.refl _) p (Guarded.relative s d p moves sites)

include d in
theorem ordinary (moves : Avoid.Moving r.inner) {z : I} (sites : Guarded.Sites s p z) :
    OrdinaryReports r.inner p (s.projectionEntropy p) :=
  (Guarded.source s d p moves sites).ordinary

end CutOverlaps.Guarded
