import CutOverlaps.SiteLists

/-! A plan fixes finitely many prefixes before taking the
spelling length to infinity. Each candidate is checked at
all these sites. The true and false probabilities, costs and
changes of law are consequences of the lists. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Cells Decision TestGeometry Anchor

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def Plans (z : I) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ u a b : ℝ, 0 < u → u < 1 → s.lyapunov p < a → a < b →
    ∃ (q m k : ℕ) (H : Fin q → Word A m) (κ γ β t : ℝ)
      (c : ℕ → ℕ → ℤ) (S : ℕ → Set (Path A)) (l M : ℕ → ℕ)
      (w : ∀ n, Draw p (c n) k (S n) m (l n) β),
      0 < κ ∧ 0 < γ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < t ∧ s.lyapunov p + t*(s.lyapunov p+1) < b ∧
      (∀ n, κ ≤ (p.reference (c n) (k+1)).real (S n)) ∧
      ∀ᶠ n : ℕ in atTop, m+l n ≤ Signal.linearLevel t n ∧
        Listed s p z L n u a b γ (w n) H (M n)

theorem plans_sites (hp : p.Positive) {z : I} (plans : Plans s p z) :
    Guarded.Sites s p z := by
  intro L hl u a b pu lu above gap
  obtain ⟨q,m,k,H,κ,γ,β,t,c,S,l,M,w,pk,pg,pb,cap,pt,room,mass,ready⟩ :=
    plans L hl u a b pu lu above gap
  refine ⟨q,γ,β,t,fun n => (w n).copies hp n H,fun n _ => (w n).readings s.coding (M n) n,
    pg,pb,cap,pt,room,?_,?_⟩
  · intro i
    exact uniform_site p (H i) hp (fun n => (w n).measurable) pk mass
      (fun n => ((w n).gate_mass n (H i)).ge)
  filter_upwards [ready] with n hn
  exact ⟨fun _ => s.visible_longer (read_visible s p (w n) n (M n)) hn.1,tests s p hp hn.2⟩

include d in
theorem plan_ordinary (hp : p.Positive) (moves : Avoid.Moving r.inner)
    {z : I} (plans : Plans s p z) :
    OrdinaryReports r.inner p (s.projectionEntropy p) :=
  Guarded.ordinary s d p moves (plans_sites s p hp plans)

end CutOverlaps.Guarded
