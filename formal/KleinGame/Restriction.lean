import KleinGame.Slices

/-!
# Reading the isolation identities on local invariant subspaces

Every slice sees the same scalar for an isolated word. Hence that
word is scalar on the entire local span and on every invariant
subspace it contains.
-/

noncomputable section
namespace KleinGame.Lower

open Module

variable {X : Q → Type} {R : Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (A : (j : Q) → Q → Mat (X j)) (Ψ : R → Labels X → ℂ)
  (hA : ∀ j s, A j s * A j s = 1) (h : ∀ r, Wins A (Ψ r)) (i : Q)

include hA h in
theorem scalar_action {w : List (Fin 8)} {s : Bool} {u : List Q} (hc : Isolates w s u)
    (v : X i → ℂ) (hv : v ∈ localSpan Ψ i) :
    Matrix.toLin' (read (A i) u) v = sign s • v := by
  let t := w.map (shiftRow i)
  have he (j : Q) : actions A t j = read (A j) (reduce (columns i w j)) := by
    rw [read_reduce _ (hA j)]
    simp only [actions, t, List.map_map, columns, Function.comp_def]
  have hm (j : Q) (hj : j ≠ i) : actions A t j = 1 := by
    rw [he, (hc i).2, if_neg hj]
    rfl
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨r,y⟩,rfl⟩ := hv
    have ha := slice_site i (actions A t) hm (Ψ r) y
    rw [read_all A (Ψ r) (h r) t, he, (hc i).2, if_pos rfl, read_reduce _ (hA i),
      show oddBit t = s from (hc i).1] at ha
    exact ha.symm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

abbrev Stable (S : Submodule ℂ (X i → ℂ)) : Prop :=
  ∀ s, ∀ v ∈ S, Matrix.toLin' (A i s) v ∈ S

variable (S : Submodule ℂ (X i → ℂ)) (st : Stable A i S)

def letter (s : Q) : End ℂ S := (Matrix.toLin' (A i s)).restrict (st s)

include hA in
theorem letter_square (s : Q) : letter A i S st s * letter A i S st s = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change Matrix.toLin' (A i s) (Matrix.toLin' (A i s) (v : X i → ℂ)) = _
  rw [← Matrix.toLin'_mul_apply, hA, Matrix.toLin'_one]
  rfl

theorem letter_read (w : List Q) (v : S) :
    ((read (letter A i S st) w v : S) : X i → ℂ) =
      Matrix.toLin' (read (A i) w) (v : X i → ℂ) := by
  induction w with
  | nil =>
    rw [show read (A i) [] = 1 from rfl, Matrix.toLin'_one]
    rfl
  | cons s w ih =>
    change Matrix.toLin' (A i s) ((read (letter A i S st) w v : S) : X i → ℂ) =
      Matrix.toLin' (A i s * read (A i) w) _
    rw [ih, Matrix.toLin'_mul_apply]

include hA h in
theorem scalar_word (hs : S ≤ localSpan Ψ i)
    {w : List (Fin 8)} {s : Bool} {u : List Q} (hc : Isolates w s u) :
    read (letter A i S st) u = sign s • 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (letter_read A i S st u v).trans (scalar_action A Ψ hA h i hc _ (hs v.property))

end KleinGame.Lower
