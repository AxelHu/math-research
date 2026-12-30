module

public import OrderedSquarefree.Slices

@[expose] public section

/-! # Adding a column by a difference of translates -/

namespace OrderedPhases.Squarefree

variable {I X B : Type*} {D E : I → Type*} [Group B] [∀ i, Group (E i)]
    (L : ∀ i, X → D i) (R : ∀ i, B →* E i)

def combined := paired L (fun i => R i)

def translate (u : B) : (X × B → ℤ) →ₗ[ℤ] (X × B → ℤ) where
  toFun z x := z (x.1, u * x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def move (u : B) (x : X × B) := (x.1, u⁻¹*x.2)

variable [Fintype X] [Fintype B] {L R}

lemma eval_translate (u : B) (z f : X × B → ℤ) :
    eval f (translate u z) = eval (fun x => f (move u x)) z := by
  rw [eval_int, eval_int]
  let e := Equiv.prodCongr (Equiv.refl X) (Equiv.mulLeft u)
  exact Fintype.sum_equiv e _ _ (fun x => by simp [e, move, translate, Prod.map])

lemma total_translate (u : B) (z : X × B → ℤ) :
    ∑ x, translate u z x = ∑ x, z x := by
  simpa [eval_int] using eval_translate u z (fun _ => 1)

lemma Balanced.translate {s : Finset I} {z : X × B → ℤ} (h : Balanced (combined L R) s z)
    (u : B) : Balanced (combined L R) s (translate u z) := by
  intro j hj f
  rw [eval_translate]
  simpa only [move, combined, paired, map_mul] using
    h j hj (fun y => f (y.1, R j u⁻¹ * y.2))

lemma difference {s : Finset I} {z : X × B → ℤ} (h : z ∈ words (combined L R) s)
    [DecidableEq I] (i : I) (u : B) (hu : R i u = 1) :
    z - translate u z ∈ words (combined L R) (insert i s) := by
  obtain ⟨w, hw, hc⟩ := h
  refine ⟨w ++ opposite (send (move u) w), ?_, ?_⟩
  · intro j hj
    rw [readWord_append, readWord_opposite, send_read]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [move, combined, paired, hu]
    have ht : readWord (fun x => FreeGroup.of (combined L R j (move u x))) w = 1 := by
      simpa only [move, combined, paired, map_mul] using
        hw.read j hj (fun y => FreeGroup.of (y.1, R j u⁻¹ * y.2))
    rw [ht, hw j hj, inv_one, one_mul]
  intro f
  rw [signed_append, signed_opposite, send_signed, hc, hc, map_sub, eval_translate, sub_eq_add_neg]

end OrderedPhases.Squarefree
