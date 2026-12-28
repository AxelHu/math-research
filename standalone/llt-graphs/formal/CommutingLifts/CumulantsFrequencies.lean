module
public import CommutingLifts.CumulantsOrthogonal

/-!
# Orbits of words and realization of any prescribed frequency table
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

def freq (w : V → I) (i : I) := ∑ x, if w x = i then 1 else 0

theorem fiber (w : V → I) (i : I) :
    Fintype.card {x // w x = i} = freq w i := by
  rw [Fintype.card_subtype,card_filter]
  rfl

theorem freq_perm (w : V → I) (g : Perm V) : freq (w ∘ g) = freq w := by
  funext i
  exact Equiv.sum_comp g (fun x => if w x = i then 1 else 0)

theorem same (w z : V → I) (e : freq w = freq z) :
    ∃ g : Perm V, w ∘ g = z := by
  let d (i : I) := Fintype.equivOfCardEq (show
      Fintype.card {v // z v = i} = Fintype.card {v // w v = i} by rw [fiber,fiber,e])
  let g := (Equiv.sigmaFiberEquiv z).symm.trans
    ((Equiv.sigmaCongrRight d).trans (Equiv.sigmaFiberEquiv w))
  exact ⟨g,funext fun x => (d (z x) ⟨x,rfl⟩).property⟩

variable [Fintype I]

theorem mass (w : V → I) : ∑ i, freq w i = Fintype.card V := by
  unfold freq
  rw [sum_comm]
  simp

theorem realize (r : I → ℕ) (h : ∑ i, r i = Fintype.card V) :
    ∃ u : V → I, freq u = r := by
  let e := Fintype.equivOfCardEq (show
      Fintype.card V = Fintype.card ((i : I) × Fin (r i)) by simp [Fintype.card_sigma,h])
  refine ⟨fun v => (e v).1, funext fun i => ?_⟩
  have he := e.sum_comp (fun v => if v.1 = i then 1 else (0 : ℕ))
  refine he.trans ?_
  rw [Fintype.sum_sigma,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

omit [Fintype I] in
theorem paired {J : Type*} [Fintype J] (u : V → I) (v : V → J) (i : I) :
    (∑ j, freq (fun x => (u x,v x)) (i,j)) = freq u i := by
  unfold freq
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : u x = i <;> simp [h]

theorem paired' {J : Type*} (u : V → I) (v : V → J) (j : J) :
    (∑ i, freq (fun x => (u x,v x)) (i,j)) = freq v j := by
  unfold freq
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : v x = j <;> simp [h]

end Alternant

end Cumulants

end
end CommutingLifts
