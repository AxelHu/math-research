import CutOverlaps.GroupGainLaw
import CutOverlaps.GroupGainTransport

/-! Recover the visible array on the spelled words. The value outside
the retained set is arbitrary. A bound by one mesh width transfers the
conditional entropy with a loss of at most log₂ 7 bits. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.GroupGain
open Components Angles Phase Line Dictionary Cells Geometric

variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    [Nonempty U] {f : U → ℝ → ℝ} (r : Realized f segment Unit)
    (p : Process U) {b l n L : ℕ} (W : Bool → Word U l)

def marks (b n : ℕ) := label (fun w => (Function.invFun (spell (b := b) W n) w).1)

theorem marks_iff (ne : W false ≠ W true) (u v : Groups U b n) :
    spell W n u ∈ (marks W b n).atPoint (spell W n v) ↔ u.1 = v.1 := by
  change (Function.invFun (spell W n) (spell W n u)).1 =
    (Function.invFun (spell W n) (spell W n v)).1 ↔ _
  rw [Function.leftInverse_invFun (spell_injective ne),
    Function.leftInverse_invFun (spell_injective ne)]

theorem together (ne : W false ≠ W true)
    (near : ∀ y (u v : Groups U b n), u.1 = v.1 →
      dist (TestGeometry.product f (spell W n u) (r.observation.point y))
        (TestGeometry.product f (spell W n v) (r.observation.point y)) ≤ period L) :
    Together r.observation (marks W b n) (retained W b n) L := by
  rintro y _ ⟨v,rfl⟩ _ ⟨u,rfl⟩ h
  exact near y u v ((marks_iff W ne u v).mp h)

theorem observed (hp : p.Positive) (ne : W false ≠ W true)
    (Z : (Word U b × Word U b) → Bool → Word U b → ℝ) (y : Path U)
    (t : (Fin n → Mark U b) → ℝ)
    (bound : ∀ w : Groups U b n, |(modulus ℝ).vector r.observation y (spell W n w) () -
      (selected Z n w + t w.1)| ≤ period L) :
    entropy (trials p W b n) univ (level Z n L) (label Prod.fst) ≤
      entropy (ProbabilityTheory.cond (onWords p _ (cuts b l n)) (retained W b n)) univ
        ((modulus ℝ).cells r.observation L y) (marks W b n) + loss 7 := by
  haveI := selector_prob p W hp
  have mp := (screen p W hp ne b n).2
  refine transport (C := 1) (L := L) mp ((modulus ℝ).cells r.observation L y) (marks W b n)
    (label Prod.fst) ?_ (selected Z n) (fun u => (modulus ℝ).vector r.observation y u ())
    ?_ (fun w => t w.1) ?_ ?_
  · exact fun v u h => (marks_iff W ne u v).mpr h
  · intro u v h
    have eq : (fun i => digit L 0 ((modulus ℝ).vector r.observation y v i)) =
        (fun i => digit L 0 ((modulus ℝ).vector r.observation y u i)) := h
    exact Phase.close (congrFun eq ())
  · exact fun z w e => congrArg t (show w.1 = z.1 from e)
  · simpa only [Nat.cast_one,one_mul] using bound

end CutOverlaps.GroupGain
