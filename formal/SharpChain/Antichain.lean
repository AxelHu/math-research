import SharpChain.Witness

/-! One-level antichains and the empty initial allocation. -/

noncomputable section
namespace SharpChain.Profile.Witness

open scoped Classical

def singleton (W : ℕ → ℕ) : Witness W 0 0 0 where
  carrier := Unit
  r := fun _ => 0
  w := fun _ => 0
  S := ∅
  strict := fun a b h => (h.ne (Subsingleton.elim a b)).elim
  low := rfl
  high := rfl
  inside := by simp
  nonneg := fun _ => le_rfl
  pos := by simp
  size := rfl
  width := by simp
  cross := by simp [crossMass]
  outside := by simp

def antichain (W : ℕ → ℕ) (m : ℕ) (hm : 0 < m) (hW : m ≤ W 1) :
    Witness W 2 m (unitValue m) := by
  let R := fun (_ : Fin m) (_ : Empty) => False
  have hf : FourFree R := by
    intro _ _ _ _ h
    exact False.elim h
  have h0 : (0:ℝ) < m := by exact_mod_cast hm
  have hd : missingCount R = 0 := by
    have hc := count_complement R
    simp at hc
    exact hc.2
  refine Incidence.witness hf (by decide) (fun y => nomatch y)
    (by positivity : (0:ℝ) < 1/m) (by simp) ?_ ?_ ?_
  · intro j hj hj'
    have he : j = 1 := by omega
    simpa [he] using hW
  · simp only [Fintype.card_fin,Fintype.card_eq_zero,hd,Nat.cast_zero,unitValue]
    field_simp
    ring
  norm_num [unitValue]
  apply le_of_eq
  field_simp
  ring

end SharpChain.Profile.Witness
