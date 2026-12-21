import CayleyGame.Transfer

/-! # Transfer stated on the actual orbit quotient of the row type -/

noncomputable section

namespace CayleyGame

variable {I X Q : Type*}

lemma Erases.pullback {R : Q → Q → Prop} {v : List Q} (h : Erases R v)
    (f : X → Q) {w : List X} (hw : w.map f = v) :
    Erases (fun x y => R (f x) (f y)) w := by
  induction h generalizing w with
  | nil => rw [List.map_eq_nil_iff.mp hw]; exact .nil
  | insert p s he _ ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp hw
    obtain ⟨x, u, rfl, rfl, hu⟩ := List.map_eq_cons_iff.mp hb
    obtain ⟨y, t, rfl, rfl, ht⟩ := List.map_eq_cons_iff.mp hu
    exact .insert a t he (ih (by rw [List.map_append, ha, ht]))

variable (D : Type*) [Group D] [MulAction D X]

def quotientTable (L : I → X → Q) (i : I) (z : MulAction.orbitRel.Quotient D X) : Set Q :=
  Set.range fun u : D => L i (u • z.out)

lemma quotient_equal {L : I → X → Q} (hL : Symmetries D L)
    (i : I) (x y : MulAction.orbitRel.Quotient D X) :
    quotientTable D L i x = quotientTable D L i y ↔
    ∃ u : D, L i (u • x.out) = L i y.out := by
  constructor
  · intro h
    have hy : L i y.out ∈ quotientTable D L i y := ⟨1, by simp⟩
    rw [← h] at hy
    exact hy
  · rintro ⟨u, hu⟩
    ext q
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v * u⁻¹, by simpa [← mul_smul] using (hL (v * u⁻¹) i _ _ hu).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v * u, by simpa [mul_smul] using hL v i _ _ hu⟩

variable [Fintype D] [Fintype I] [Nonempty I] [Finite X]

theorem quotient_transfer {L : I → X → Q} (hL : Symmetries D L)
    {w : List (MulAction.orbitRel.Quotient D X)} (hw : Cancels (quotientTable D L) w) :
    ∃ v : List X, Cancels L v ∧ ∀ f : X → ℤ,
      alternating f v = (Fintype.card D : ℤ) ^ exponent D X (Fintype.card I) *
        alternating (fun z : MulAction.orbitRel.Quotient D X => orbitSum D f z.out) w := by
  have he : OrbitWord D L (w.map Quotient.out) := by
    intro i
    exact ((hw i).pullback (quotientTable D L i) rfl).map Quotient.out
      (fun x y h => (quotient_equal D hL i x y).mp h)
  obtain ⟨v, hv, ht⟩ := transfer D hL he
  exact ⟨v, hv, fun f => by rw [ht, alternating_map]⟩

end CayleyGame
