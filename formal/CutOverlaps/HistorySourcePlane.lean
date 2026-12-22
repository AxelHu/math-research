import CutOverlaps.HistorySourceFormula
import CutOverlaps.HistoryComplexOriginal

/-! The planar formula on the original family, with the single
remaining angular hypothesis imposed on a long block system. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

open Geometric Angles HolomorphicOverlaps

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem open_source (family : RealMultipliers.OpenFamily Δ φ)
    (nr : ¬ RealMultipliers.AllReal Δ φ) (nonlinear : ¬ AffineIn Δ φ) :
    ∃ K, IsCompact K ∧ IsConnected K ∧ K ⊆ Δ ∧
      (∀ i, closure (φ i '' Δ) ⊆ interior K) ∧
      ∀ᶠ n : ℕ in atTop, ∃ L, 0 < L ∧ n ≤ L ∧ L ≤ n+1 ∧
        ¬ RealMultipliers.AllReal Δ (product φ : Word A L → ℂ → ℂ) ∧
        ¬ AffineIn Δ (product φ : Word A L → ℂ → ℂ) ∧
        ∃ r : Realized (product φ : Word A L → ℂ → ℂ) K Bool,
          r.core = K ∧ r.outer ⊆ Δ ∧ r.Closing ∧
          ∀ p : Process A, p.Positive →
            (r.observation.ratio (p.blocked L) < 2 →
              FiniteAngles (p.blocked L) r.observation polar) →
            SourceConclusion Δ φ p 2 := by
  obtain ⟨K,compact,conn,sub,hull,large⟩ := open_plane family nr nonlinear
  have inside : (interior K).Nonempty := by
    obtain ⟨z,hz⟩ := family.conn.nonempty
    obtain ⟨i,_⟩ := family.moves z hz
    exact ⟨φ i z,hull i (subset_closure (mem_image_of_mem _ hz))⟩
  refine ⟨K,compact,conn,sub,hull,?_⟩
  filter_upwards [large] with n hn
  obtain ⟨L,pos,lo,hi,nonreal,na,r,core,outer,close,formula⟩ := hn
  refine ⟨L,pos,lo,hi,nonreal,na,r,core,outer,close,?_⟩
  intro p hp angles
  exact source_formula family compact sub inside pos r p 2
    (formula _ (p.positive_blocks hp L) angles)

end CutOverlaps.History
