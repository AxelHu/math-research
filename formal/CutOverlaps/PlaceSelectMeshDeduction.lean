import CutOverlaps.PlaceSelectMeshReport

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

namespace Layout

variable (s : Layout W a q μ l L)

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {u t v : ℕ}

theorem valid (live : 1 ≤ M) (high : W.C*(m+1)^2*(u+n+1) ≤ v)
    (short : L*n*d ≤ m) (g : Row s.G d) :
    W.Valid a (s.pattern g) (fun w => s.report p d v (s.turn d (g,w))) m t u := by
  constructor
  · intro x w
    rw [s.pattern_word]
    exact (s.size _ _).trans short
  intro x y _ w same z hz
  rw [s.pattern_word,s.pattern_word]
  exact (s.accurate p live same.symm hz).trans (History.Jet.anti high)

theorem price (live : 1 ≤ M) (hn : 0 < n) (hd : 0 < d)
    (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    (low : W.C*(L*n*d) ≤ t) (mid : t ≤ u) (high : W.C*(L*n*d+1)^2*(u+n+1) ≤ v) :
    conditional μ (a.tag t) (a.tag u) ≤
      Cells.entropy q.paths univ (s.actual p d v) (s.reveal d t) / d +
        ((occupied (a.tag u):ℝ) - occupied (a.tag t)) * slack M n := by
  letI : Nonempty A := ⟨i⟩
  letI : Nonempty X := ⟨s.target (Classical.arbitrary _)⟩
  have factor : Factors q.ν s.key s.target s.mass μ := s.law
  have e := table_entropy q.ν s.key s.target factor pos
    (fun x j => a.tag t (x j)) (s.report p d v)
  rw [show Cells.entropy q.paths univ (s.actual p d v) (s.reveal d t) = _ from e]
  exact W.estimate a live hn s.enough hd low mid s.pattern (s.turn d) (s.report p d v)
    (fun _ => Finset.prod_nonneg (fun _ _ => s.nonneg _))
    (wordLaw_total s.total d) s.samples (fun g _ => s.valid p live high le_rfl g) pos total

end Layout
end Shield

end CutOverlaps.History.Sets
