import CutOverlaps.PlaneGainTransport
import CutOverlaps.GroupGainReading

/-! Read both polar coordinates from the actual retained words.
The normalization from base-two modulus to natural logarithm only
shrinks the error in the real coordinate. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells
open MobiusOverlaps.Cuts Components Angles Phase Geometric

variable {E : Set ℂ} {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U]
    [Fintype U] [Nonempty U] {f : U → ℂ → ℂ} (r : Realized f E Bool)
    (p : Process U) {b l n L M : ℕ} (W : Bool → Word U l)

theorem close_words (ne : W false ≠ W true)
    (near : ∀ y (u v : Groups U b n), u.1 = v.1 →
      dist (TestGeometry.product f (spell W n u) (r.observation.point y))
        (TestGeometry.product f (spell W n v) (r.observation.point y)) ≤ period L) :
    Together r.observation (marks W b n) (retained W b n) L := by
  rintro y _ ⟨v,rfl⟩ _ ⟨u,rfl⟩ h
  exact near y u v ((marks_iff W ne u v).mp h)

theorem read_polar (hp : p.Positive) (ne : W false ≠ W true)
    (Z : (Word U b × Word U b) → Bool → Word U b → ℂ) (y : Path U)
    (t : (Fin n → Mark U b) → ℂ)
    (bound : ∀ w : Groups U b n, ∃ k : ℤ, |k| ≤ (M:ℤ) ∧
      dist (Complex.log (deriv (TestGeometry.product f (spell W n w)) (r.observation.point y)))
        (selected Z n w + t w.1 + (k:ℂ) * (2 * Real.pi * Complex.I)) ≤ period L) :
    entropy (trials p W b n) univ (planeLevel Z n L) (label Prod.fst) ≤
      entropy (ProbabilityTheory.cond (onWords p _ (cuts b l n)) (retained W b n)) univ
        (polar.cells r.observation L y) (marks W b n) + surcharge M := by
  haveI := selector_prob p W hp
  have mp := (screen p W hp ne b n).2
  refine transfer (L := L) (M := M) mp (polar.cells r.observation L y) (marks W b n)
    (label Prod.fst) ?_ (selected Z n)
    (fun u => Complex.log (deriv (TestGeometry.product f u) (r.observation.point y)))
    ?_ (fun w => t w.1) ?_ bound
  · exact fun v u h => (marks_iff W ne u v).mpr h
  · intro u v h
    have eq : (fun i => digit L 0 (polar.vector r.observation y v i)) =
        (fun i => digit L 0 (polar.vector r.observation y u i)) := h
    exact of_polar (Phase.close (congrFun eq false)) (Phase.close (congrFun eq true))
  · exact fun z w e => congrArg t (show w.1 = z.1 from e)

end CutOverlaps.PlaneGain
