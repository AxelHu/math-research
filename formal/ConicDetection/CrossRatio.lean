import ConicDetection.Classification
import ConicDetection.Change

/-!
# Classification for actual permutations on arbitrary ordered sites

The order of the eight sites specifies which of the eight positions in the
layout each site occupies. The first three determine the projective frame.
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F] [DecidableEq F] {p : Fin 8 → Option F} {q : Sites F}

/-- The five cross-ratios with the first three sites. The fallback value
is never used on a list of distinct points. -/
def cross (p : Fin 8 → Option F) : Sites F :=
  let g := normalization (p 0) (p 1) (p 2)
  let f := fun i => (g.act (p i)).getD 0
  ⟨f 3, f 4, f 5, f 6, f 7⟩

theorem cross_sites (hp : Function.Injective p) :
    (cross p).pts = (normalization (p 0) (p 1) (p 2)).act ∘ p ∧ Good (cross p) := by
  let g := normalization (p 0) (p 1) (p 2)
  have h01 := hp.ne (by decide : (0 : Fin 8) ≠ 1)
  have h02 := hp.ne (by decide : (0 : Fin 8) ≠ 2)
  have h12 := hp.ne (by decide : (1 : Fin 8) ≠ 2)
  have hinj := (g.injective (normalization_det h01 h02 h12)).comp hp
  obtain ⟨h0,h1,h2⟩ := normalizes h01 h02 h12
  have hfin (i : Fin 8) (hi : i ≠ 0) :
      some ((g.act (p i)).getD 0) = g.act (p i) := by
    have hn : g.act (p i) ≠ none := fun h => hi (hinj (h.trans h0.symm))
    cases ht : g.act (p i)
    · exact (hn ht).elim
    · rfl
  have he : (cross p).pts = g.act ∘ p := by
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact hfin 3 (by decide)
    · exact hfin 4 (by decide)
    · exact hfin 5 (by decide)
    · exact hfin 6 (by decide)
    · exact hfin 7 (by decide)
  exact ⟨he, by unfold Good; rw [he]; exact hinj⟩

omit [DecidableEq F] in
theorem Good.five (hs : Good q) : Five q.pts :=
  ⟨⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩, q.a, q.b, ⟨3,rfl⟩, ⟨4,rfl⟩, hs.a0, hs.a1, hs.b0, hs.b1, hs.ab⟩

variable [Fintype F] {ψ : AddChar F ℂ}

/-- Iff for each of H, N, I, J and K with the prescribed permutations.
No assumption on permutation enumeration is needed for this theorem. -/
theorem cross_ratio_iff (l : Layout) (hF : ringChar F ≠ 2)
    (hψ : ψ.IsPrimitive) (hp : Function.Injective p) :
    Effective p (wire l) (wire l) ψ ↔ Chart l (cross p) := by
  obtain ⟨he, hs⟩ := cross_sites hp
  have hg := normalization_det (hp.ne (by decide : (0 : Fin 8) ≠ 1))
    (hp.ne (by decide : (0 : Fin 8) ≠ 2)) (hp.ne (by decide : (1 : Fin 8) ≠ 2))
  have hf := hs.five
  rw [he] at hf
  rw [effective_change hF hψ hg hf, ← he, effective_layout_iff hF hψ hs]

end ConicDetection.Four
