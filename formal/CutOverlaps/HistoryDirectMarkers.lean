import CutOverlaps.HistoryDirectFrames

/-! For every sufficiently large common length, actual markers
give quantitative finite-jet recognition on the compact test set. -/

noncomputable section
open Set Filter Topology RealMultipliers
open scoped Classical
namespace CutOverlaps.History.Direct
open AnalyticField Sets

variable {A : Type*} {f : A → ℂ → ℂ} {Ω K I V : Set ℂ} {q x : ℂ}
    {w : List A} {n s d : ℕ} {F : OpenFamily Ω f} {D : ℝ} {i : A}


variable [Fintype A] [Nonempty A] (p : Normal F K D I V i q)

def charts (w : Fin s → List A) : Fin s → MarkerChart I :=
  fun j => restrict (wordChart F (w j)) p.base

theorem markers (d s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : Fin s → List A, (∀ j, (w j).length = n) ∧
      Function.Injective w ∧
      LinearIndependent ℂ (markerField (charts p w) (@Fin.val (d+1))) ∧
      ∀ l : List (Fin s), l.Nodup → (∀ j, j ∈ l) →
        JetRecognition (charts p w) (@Fin.val (d+1)) l := by
  let h := wordChart F []
  have inf : Ω.Infinite := p.core.infinite.mono p.core.sub
  have event := Markers.long (K := ℂ) (V := AnalyticField Ω)
    (action F) (faithful F) (no_finite p)
    (FiniteDimensional.span_of_finite ℂ (finite_range (columns h d)))
    (fixed_span F inf p.toLinearLetter d) s
  obtain ⟨N,ok⟩ := eventually_atTop.1 event
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨b,ind⟩ := ok m (by omega)
  let w := fun j => (List.ofFn (b j)).reverse
  have hi : LinearIndependent ℂ (markerField (charts p w) (@Fin.val (d+1))) :=
    restricted (fun j => wordChart F (w j)) d F.conn.isPreconnected inf p.base p.room
      (by simp only [w,visit F inf]; exact ind)
  refine ⟨w,fun j => by simp [w],?_,hi,fun l nd all =>
    marker_jet_recognition p.compact p.conn.isPreconnected (charts p w) _ l nd all hi⟩
  intro j k same
  have eq : markerField (charts p w) (@Fin.val (d+1)) (j,0) =
      markerField (charts p w) (@Fin.val (d+1)) (k,0) := by
    funext x
    simp only [markerField,charts,same]
  exact congrArg Prod.fst (hi.injective eq)


end CutOverlaps.History.Direct
