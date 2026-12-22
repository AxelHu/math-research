import CutOverlaps.HistoryDetection

/-! Build the analytic trials entirely from the first-return hypotheses.
Solutions need only be chosen at allowed positions. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots


variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
  {f : A → Action X} {g : Extension f Y} {φ : A → ℂ → ℂ}
  {Ω O U V : Set ℂ} [CompactSpace U] {q : RegularSystem φ U V}
  {K D D' J P N n s l d b ℓ : ℕ} {η B δ : ℝ} {x y : Path A}
  {R : ℕ → ℂ → ℂ}

theorem PairTest.make (h : PairTest g B N n s l x y)
    (dom : Neighborhood Ω O φ) (sub : O ⊆ U) (link : Bridge f q Ω K)
    (room : Room g D) (a : Ample K D J N) (hJ : 0 < J)
    (outer : Room q.extension D') (a' : Ample K D' J N) (limit : tolerance J ≤ δ)
    (prop : ∀ i, Propagation.Reach O (φ i '' closure Ω) (closure Ω) P)
    (hp : 0 < P) (base : Base K P η B) (hℓ : 0 < ℓ)
    (hn : 0 < n) (hs : n ≤ s) (length : spanLength n s (l+2) ≤ N) :
    ∃ R, Probe Ω O φ η B (budget K N) δ n s l ℓ x y R := by
  have exists_sol (d : ℕ) (hd : Allowed n s l d) :=
    h.lift hn hs length hd link outer a' hJ
  choose! R runs using exists_sol
  have hU : O ⊆ interior U := (subset_interior_iff_isOpen.mpr dom.outer).trans
    (interior_mono sub)
  refine ⟨R,?_,?_,?_,fun _ => h.detect dom sub link room a hJ prop hp base hℓ length runs,?_⟩
  · exact fun z hz => (runs 0 (.inl rfl)).1.origin z (sub (dom.contains hz))
  · intro d hd
    obtain ⟨sol,near⟩ := runs d hd
    exact ⟨sol.analytic.mono hU,fun z hz => (near z (sub hz)).trans limit⟩
  · intro b d hb he z hz
    exact Solution.sends q (runs _ hb).1 (runs _ he).1 z (sub (dom.contains hz))
  · intro z hz
    exact h.last length base.one link outer a' hJ (runs _ (.inr (.inl rfl))).1 z
      (sub (dom.contains hz))

end CutOverlaps.History
