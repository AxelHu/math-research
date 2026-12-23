import CutOverlaps.PlaceSelectBaselineMarker

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)


variable (W : Plan φ I (Fintype.card A)) (Q : Slotted W.S) {δ : ℝ}

/-- Choose one label accuracy and one subsequence before choosing the
markers and the full experimental law. Every fixed refinement is affordable,
and the old contribution approaches its entire stationary information. -/
theorem baseline (w : ℕ → List A) (start : ℕ) (pos : 0 < δ) :
    ∃ c ≥ start, ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ i, 0 < j i) ∧
      ∀ C : ℕ, ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
        let n := j i
        let m := repeats p W Q n
        ∀ hn : 0 < n, let a := front p (w n) hn
        c*n ≤ depth (Layout.first n / 8) ∧
        m * Q.q.limit p ≤ Dictionary.price (Q.q.roll m) (Q.q.oldTag p (w n) (c*n)) + τ*n ∧
        (∀ E ≥ stamp W Q c,
          Disks.Stable φ I (w n) (spelling F) (a.tag (c*n)) (E*n) ∧
          Disks.Stable φ I (w n) (Q.q.row (k := m)) (Q.q.oldTag p (w n) (c*n)) (E*n)) ∧
        Affordable p W Q a (w n) c C δ := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨r,old⟩ := old_gain p W Q
  obtain ⟨c,high,j,grows,live,low⟩ := select_baseline p W Q Fintype.card_pos
    (fun n hn => front p (w n) hn) w pos (max start r)
  have main := (le_max_right _ _).trans high
  refine ⟨c,(le_max_left _ _).trans high,j,grows,live,?_⟩
  intro C τ tol
  filter_upwards [low C,grows.tendsto_atTop.eventually (old τ tol),
    grows.tendsto_atTop.eventually (eventually_ge_atTop c),
    grows.tendsto_atTop.eventually (eventually_ge_atTop Q.slots)] with i rest prior early full
  intro n m hn a
  exact ⟨large_first early,prior c main (w n),fun _ hi =>
    stable_labels p W Q _ hn full hi,rest hn⟩

end Shield

end CutOverlaps.History.Sets
