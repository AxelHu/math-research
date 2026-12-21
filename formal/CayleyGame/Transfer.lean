import CayleyGame.Evaluation

/-!
# Orbit lifting for an arbitrary finite table

Represent each quotient row by any of its original rows. Two
representatives give the same quotient question precisely when a
translate of one gives the original question of the other.
-/

noncomputable section

namespace CayleyGame

variable {I X Q : Type*} (D : Type*) [Group D] [MulAction D X]

def Cancels (L : I → X → Q) (w : List X) : Prop := ∀ i, Erases Eq (w.map (L i))

def OrbitWord (L : I → X → Q) (w : List X) : Prop :=
  ∀ i, Erases (fun x y => ∃ u : D, L i (u • x) = L i y) w

/-- Quotient words retain the genuine alternating order, independently
of the representatives and of the cancelling pairs chosen by each player. -/
lemma OrbitWord.even [Nonempty I] {L : I → X → Q} {w : List X} (h : OrbitWord D L w) :
    Even w.length := (h (Classical.choice ‹Nonempty I›)).even

def kernels (L : I → X → Q) (i : I) : Subgroup (FreeGroup X) :=
  (FreeGroup.map (L i)).ker

instance kernels_normal (L : I → X → Q) (i : I) : (kernels L i).Normal :=
  inferInstanceAs (FreeGroup.map (L i)).ker.Normal

lemma canonical (L : I → X → Q) : Compatible L (kernels L) FreeGroup.of := by
  intro i x y h
  apply QuotientGroup.eq.mpr
  unfold kernels
  rw [MonoidHom.mem_ker, map_mul, map_inv, FreeGroup.map.of, FreeGroup.map.of, h,
    inv_mul_cancel]

lemma project {L : I → X → Q} {w : List X} (hw : OrbitWord D L w)
    {φ : X → FreeGroup X} (hc : Compatible L (kernels L) φ)
    (hs : ∀ i x, Stable D (kernels L i) φ x) (i : I) :
    FreeGroup.map (L i) (read φ true w) = 1 := by
  change read φ true w ∈ kernels L i
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, read_map]
  refine (hw i).read_one _ ?_ _
  rintro x y ⟨u, hu⟩
  exact (hs i x u).symm.trans (hc i _ _ hu)

variable [Fintype D] [Fintype I] [Nonempty I] [Finite X]

/-- The identity holds for every integer test f, hence for every
individual signed row count. No freeness of the action is assumed. -/
theorem transfer {L : I → X → Q} (hL : Symmetries D L) {w : List X} (hw : OrbitWord D L w) :
    ∃ v : List X, Cancels L v ∧ ∀ f : X → ℤ,
      alternating f v =
        (Fintype.card D : ℤ) ^ exponent D X (Fintype.card I) * alternating (orbitSum D f) w := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    have hw' : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact isEmptyElim x
    exact ⟨[], fun _ => .nil, by simp [hw', alternating]⟩
  | inr h =>
    obtain ⟨φ, c, hc, hs, hp⟩ := normalize D hL (canonical L)
    obtain ⟨l, hl⟩ : ∃ l, FreeGroup.mk l = read φ true w := Quot.exists_rep _
    let b := Classical.choice h
    refine ⟨pad b l, ?_, fun f => ?_⟩
    · intro i
      rw [pad_map]
      apply pad_cancels
      rw [← FreeGroup.map.mk, hl, project D hw hc hs i]
    · rw [pad_evaluation, hl, evaluate D hp (hw.even D), Nat.cast_pow]

end CayleyGame
