module
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Linarith

/-!
# Determination of ordered transfers by the shear and the two-ended pairing
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Slopes

variable {A V K : Type*}

/-- An input in a primitive direction. The proof below only uses positivity,
so primitivity and the degree of the label need not be part of this type. -/
structure Ray (A : Type*) where
  d : ℕ
  e : ℕ
  hd : 0 < d
  he : 0 < e
  label : A

namespace Ray

def swap (v : Ray A) : Ray A := ⟨v.e, v.d, v.he, v.hd, v.label⟩

/-- The result is used only on the high part of a list. -/
def subtract (v : Ray A) : Ray A :=
  if h : v.e < v.d then
    ⟨v.d - v.e, v.e, Nat.sub_pos_of_lt h, v.he, v.label⟩
  else v

end Ray

abbrev Family (A : Type*) := List (Ray A)

def reflect (c : Family A) : Family A := (c.map Ray.swap).reverse

def low (c : Family A) : Family A := c.filter fun v => decide (v.d < v.e)

def middle (c : Family A) : Family A := c.filter fun v => decide (v.d = v.e)

def lowerHigh (c : Family A) : Family A :=
  (c.filter fun v => decide (v.e < v.d)).map Ray.subtract

def mass (c : Family A) : ℕ := (c.map fun v => v.d + v.e).sum

theorem mass_reflect (c : Family A) : mass (reflect c) = mass c := by
  simp only [mass, reflect, List.map_reverse, List.sum_reverse, List.map_map]
  simp only [Function.comp_def, Ray.swap, add_comm]

lemma mass_cons (v : Ray A) (c : Family A) :
    mass (v :: c) = v.d + v.e + mass c := by simp [mass]

lemma mass_low_le (c : Family A) : mass (low c) ≤ mass c := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons v c ih =>
    by_cases h : v.d < v.e
    · rw [show low (v :: c) = v :: low c by simp [low, h], mass_cons, mass_cons]
      exact Nat.add_le_add_left ih _
    · rw [show low (v :: c) = low c by simp [low, h], mass_cons]
      omega

theorem mass_low_lt (c : Family A) (h : ∃ v ∈ c, v.e ≤ v.d) :
    mass (low c) < mass c := by
  induction c with
  | nil => simp at h
  | cons v c ih =>
    by_cases p : v.d < v.e
    · rw [show low (v :: c) = v :: low c by simp [low, p], mass_cons, mass_cons]
      apply Nat.add_lt_add_left
      apply ih
      obtain ⟨w, hw, hd⟩ := h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (Nat.not_lt_of_ge hd p).elim
      · exact ⟨w, hw, hd⟩
    · rw [show low (v :: c) = low c by simp [low, p], mass_cons]
      have := mass_low_le c
      have := v.hd
      omega

theorem mass_high_lt (c : Family A) (hc : c ≠ []) :
    mass (lowerHigh c) < mass c := by
  induction c with
  | nil => contradiction
  | cons v c ih =>
    have h : mass (lowerHigh c) ≤ mass c := by
      by_cases q : c = []
      · subst c
        exact Nat.le_refl _
      · exact (ih q).le
    have := v.he
    by_cases p : v.e < v.d
    · rw [show lowerHigh (v :: c) = v.subtract :: lowerHigh c by
            simp [lowerHigh, p], mass_cons, mass_cons]
      simp only [Ray.subtract, dite_eq_left p]
      omega
    · rw [show lowerHigh (v :: c) = lowerHigh c by simp [lowerHigh, p], mass_cons]
      omega


/-- The operator of one direction of slope one is specified in advance.
The same twist must act on all boundary degrees. -/
structure Follows (pair : V → V → K) (twist undo : V → V)
    (diag R : Family A → V → V) : Prop where
  empty : R [] = id
  shear : ∀ c x, R c x = R (low c) (twist (diag (middle c) (R (lowerHigh c) (undo x))))
  adjoint : ∀ c u v, pair u (R c v) = pair (R (reflect c) u) v

/-- Rigidity for a list of directions. Matching the shear data and adjunction
forces equality also on words whose slopes are all strictly less than one. -/
theorem determined {pair : V → V → K} {twist undo : V → V}
    {diag F G : Family A → V → V}
    (sep : ∀ x y, (∀ u, pair u x = pair u y) → x = y)
    (hF : Follows pair twist undo diag F) (hG : Follows pair twist undo diag G) :
    F = G := by
  suffices h : ∀ k c, mass c ≤ k → F c = G c from funext fun c => h _ c le_rfl
  intro k
  induction k with
  | zero =>
    rintro (_ | ⟨v,c⟩) h
    · exact hF.empty.trans hG.empty.symm
    · rw [mass_cons] at h
      have := v.hd
      omega
  | succ k ih =>
    have step (c : Family A) (hc : mass c ≤ k + 1) (h : ∃ v ∈ c, v.e ≤ v.d) :
        F c = G c := by
      have hn : c ≠ [] := by
        intro he
        simp [he] at h
      have p := mass_low_lt c h
      have q := mass_high_lt c hn
      funext x
      rw [hF.shear c, hG.shear c, ih (low c) (by omega), ih (lowerHigh c) (by omega)]
    intro c hc
    by_cases h : ∃ v ∈ c, v.e ≤ v.d
    · exact step c hc h
    cases c with
    | nil => exact hF.empty.trans hG.empty.symm
    | cons v c =>
      have hv : v.d < v.e := Nat.lt_of_not_ge fun hn =>
        h ⟨v, List.mem_cons_self, hn⟩
      have p := step (reflect (v :: c)) (by rwa [mass_reflect])
        ⟨v.swap, by simp [reflect], hv.le⟩
      funext x
      apply sep
      intro u
      rw [hF.adjoint, hG.adjoint, p]

end Slopes

end
end CommutingLifts
