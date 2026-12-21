import CutOverlaps.DifferenceUniform

/-! There are arbitrarily many distinct coded points even
without referring to a probability measure. Repeatedly
prepend a single contracting letter to a nonfixed address. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components Phase

variable {A K : Type*} [MeasurableSpace A] [Nonempty A]
    {g : A → ℂ → ℂ} {I J : Set ℂ} {r : RegularSystem g I J}
    (s : Presentation r.inner K)

theorem nodes (moves : Avoid.Moving r.inner) (q : ℕ) :
    ∃ u : Fin q → Path A, Function.Injective (fun i => s.point (u i)) := by
  let a := Classical.arbitrary A
  let c : Path A := fun _ => a
  let z := s.point c
  have fixed : g a z = z := congrArg Subtype.val (s.step c)
  obtain ⟨v,w,sep⟩ := Anchor.distinct s moves
  obtain ⟨u,away⟩ : ∃ u, (s.point u:ℂ) ≠ z := by
    by_contra! eq
    exact sep ((eq w).trans (eq v).symm)
  let word : ℕ → Path A := Nat.rec u (fun _ t => Anchor.sample 1 t c)
  let y (n : ℕ) := s.point (word n)
  have step (n : ℕ) : (y (n+1):ℂ) = g a (y n) :=
    Anchor.sample_value s 1 (word n) c
  have outside (n : ℕ) : (y n:ℂ) ≠ z := by
    induction n with
    | zero => exact away
    | succ n ih =>
      rw [step]
      exact fun eq => ih (r.injective a (r.sub (y n).property) (r.sub z.property)
        (eq.trans fixed.symm))
  have dec : StrictAnti (fun n => dist (y n:ℂ) (z:ℂ)) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have less := r.strict a _ (r.sub (y n).property) _ (r.sub z.property) (outside n)
    rw [fixed,←step] at less
    exact less
  refine ⟨fun i => word i.val,fun i j h => Fin.ext (dec.injective ?_)⟩
  exact congrArg (fun y : I => dist (y:ℂ) (z:ℂ)) h

end CutOverlaps.Interpolate
