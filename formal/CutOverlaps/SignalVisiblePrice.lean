import CutOverlaps.SignalLengths

/-! Arbitrary finite point readings and a linear number of
future symbols have sublinear conditional information given
a product report finer than the Lyapunov scale. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Signal

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem visible_price {b β : ℝ} (pos : 0 < β)
    (room : s.lyapunov p + β*(s.lyapunov p+1) < b)
    {R O : ℕ → Cells (Path A)}
    (spells : ∀ᶠ n : ℕ in atTop, (words A n).refines (R n))
    (precise : ∀ᶠ n : ℕ in atTop, Accurate r.inner n (R n) (tolerance (b*n)))
    (read : ∀ᶠ n : ℕ in atTop, s.visible n (linearLevel β n) (O n)) :
    Tendsto (fun n => cmi p.law (words A n) (O n) (R n) / n) atTop (𝓝 0) := by
  have speed := s.lyapunov_positive d live sub p
  have aux : 0 < s.lyapunov p+1 := by positivity
  have bound : 0 < β*(s.lyapunov p+1) := by positivity
  have above : s.lyapunov p < b := by linarith only [room,bound]
  obtain ⟨t,low,high⟩ := exists_between
    (show β*(s.lyapunov p+1) < b-s.lyapunov p by linarith only [room])
  let m := linearLevel β
  let Y := s.observed s.on_core
  apply slope_error (s := s.projectionEntropy p) (fun _ => cmi_nonneg _ _ _ _) pos
  intro c lt
  obtain ⟨a,ha,below,front⟩ := s.approaching d live sub p lt
  obtain ⟨C,back⟩ := s.affine_gain d live sub p
    (show s.lyapunov p < s.lyapunov p+1 by linarith) lt
  let V (n : ℕ) := s.coding.cell 0 (linearLevel a n)
  let U (n : ℕ) := s.coding.cell 0 (linearLevel t n)
  have witness (n : ℕ) : ∃ X : Cells I, s.visible n (m n) (O n) →
      s.fineRead (Y.read X) (b*n) ∧ (Y.read X).refines (V n) ∧
      cmi p.law (words A n) (O n) (R n) ≤
        cmi p.law (words A n) ((Grid.moved (words A (m n)) n).pair (Y.read X)) (R n) + 1 := by
    by_cases h : s.visible n (m n) (O n)
    · obtain ⟨X,good⟩ := s.enhance p h (b*n) (linearLevel a n) (R n)
      exact ⟨X,fun _ => good⟩
    exact ⟨blank _,fun hn => (h hn).elim⟩
  choose X check using witness
  let Q (n : ℕ) := Y.read (X n)
  have fine : ∀ᶠ n : ℕ in atTop, s.fineRead (Q n) (b*n) :=
    read.mono fun n hn => (check n hn).1
  let e (n : ℕ) := exteriorInfo p (n+m n) + exteriorInfo p (m n) +
    entropy p.law univ (V n) (R n) +
    entropy p.law univ (Grid.moved (U n) n) ((R n).pair (Q n))
  refine ⟨C+1,e,?_,?_⟩
  · have frontLimit := s.forward_price d live sub p ha.le below above precise
    have backLimit := s.inverse_price d live sub p (bound.trans low).le
      (by linarith only [high]) precise fine
    have total := ((short_exterior p pos).add frontLimit).add backLimit
    simpa only [←add_div,add_zero] using total
  filter_upwards [front,read,spells,fits pos aux.le low C] with n initial vis ref enough
  obtain ⟨_,grid,honest⟩ := check n vis
  have charge := Signal.reading p Y ref (m n) (U n) (X n) grid
    (O := (Grid.moved (words A (m n)) n).pair (Q n)) (fun _ => Subset.rfl)
  have gain : (m n:ℝ)*c-C ≤ Chunk.gain p (U n) (m n) := back _ _ enough
  have point : Y.pointInfo p (n+m n) ≤
      ((n:ℝ)+m n)*s.projectionEntropy p+exteriorInfo p (n+m n) := by
    rw [show Y = s.observed s.on_core from rfl,
      s.info_eq s.on_core (injective_inner r) p,Nat.cast_add]
    exact add_le_add le_rfl (Y.tail_le p (s.reads_future s.on_core) _)
  change c*n ≤ entropyOf p (V n) at initial
  change _ ≤ cmi p.law (words A n) ((Grid.moved (words A (m n)) n).pair (Q n)) (R n)+1 at honest
  unfold e
  dsimp only [Q,m] at honest point gain charge ⊢
  linarith only [honest,point,gain,charge,initial]

end CutOverlaps.Phase.Presentation
