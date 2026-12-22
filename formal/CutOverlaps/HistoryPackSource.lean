import CutOverlaps.HistoryPackInput
import CutOverlaps.HistorySourcePlane
import CutOverlaps.DifferenceSchwarz

/-! Endpoint on the original unbounded domain. The single input is
the planar increment theorem on a genuine separated word experiment. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

open Step Plane

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem source_of_increments (family : RealMultipliers.OpenFamily Δ φ)
    (nr : ¬ RealMultipliers.AllReal Δ φ) (na : ¬ HolomorphicOverlaps.AffineIn Δ φ)
    (p : Process A) (hp : p.Positive)
    (increment : ∀ L : ℕ, 0 < L → ∀ {Z : Set ℂ},
      ∀ q : Planar (product φ : Word A L → ℂ → ℂ) Z,
      Distortion.Data (product φ : Word A L → ℂ → ℂ) Z → Z.Nonempty → q.Separated → q.Increments (p.blocked L)) :
    SourceConclusion Δ φ p 2 := by
  obtain ⟨Z,compact,conn,sub,_,large⟩ := open_source family nr na
  obtain ⟨_,L,pos,_,_,nonreal,bent,r,core,_,_,conclusion⟩ := large.exists
  have compact' : IsCompact r.core := by rw [core]; exact compact
  have exists_data := r.system.distortion compact'
  rw [core] at exists_data
  obtain ⟨d⟩ := exists_data
  apply conclusion p hp
  intro _
  exact angles r (p.blocked L) (p.positive_blocks hp L) d r.coded conn.nonempty
    (blocked_family family pos) sub nonreal bent (fun q sep =>
      increment L pos q d conn.nonempty sep)

end CutOverlaps.History
