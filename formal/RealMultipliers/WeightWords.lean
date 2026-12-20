import RealMultipliers.Weight

/-! Realizing the weighted cycle and the edit indicator by actual finite words. -/

noncomputable section
namespace RealMultipliers.Discount
open Blocks Finset

variable {ι : Type*} {u v : List ι} {i j k : ℕ}

def tape (a : ι → ℝ) (w : List ι) (i : ℕ) : ℝ :=
  (w[i % w.length]?).elim 1 a

def value (a : ι → ℝ) (w : List ι) : ℝ := (w.map a).prod

def toll (a : ι → ℝ) : List ι → ℝ
  | [] => 0
  | b :: w => (1-a b) * value a w

def block (u : List ι) (k i : ℕ) : List ι := ((cyclic k u)[i]?).getD []

theorem tape_cycle {a : ι → ℝ} (ha : ∀ b, 0 ≤ a b) (hs : ∀ b, a b ≤ 1) (u : List ι) :
    Cycle u.length (tape a u) := by
  unfold tape
  constructor
  · intro i
    cases u[i % u.length]? with
    | none => exact zero_le_one
    | some b => exact ha b
  · intro i
    cases u[i % u.length]? with
    | none => exact le_rfl
    | some b => exact hs b
  · intro i
    rw [Nat.add_mod_left]

theorem block_length (hi : i < u.length) (k : ℕ) : (block u k i).length = k := by
  unfold block
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
  exact cyclic_full _ _ _ (List.getElem_mem _)

theorem block_letter (hi : i < u.length) (hj : j < k) :
    (block u k i)[j]? = u[(i+j) % u.length]? := by
  unfold block cyclic
  rw [starts_get _ _ hi, Option.getD_some, List.getElem?_take, if_pos hj, List.getElem?_drop]
  change (copies u (k+1))[i+j]? = _
  apply repeated_get
  rw [Nat.mul_succ]
  have hn : k ≤ u.length * k := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem value_trail {a : ι → ℝ} {p : ℕ → ℝ} {w : List ι}
    (h : ∀ j < w.length, (w[j]?).elim 1 a = p (i+j)) :
    value a w = trail p i w.length := by
  induction w generalizing i with
  | nil => simp [value, trail]
  | cons b w ih =>
    have hb : a b = p i := by simpa using h 0 (by simp)
    have hw := ih (i := i+1) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (j+1) (by simpa using hj))
    rw [List.length_cons, trail, ← hw, ← hb]
    simp [value]

theorem toll_block (a : ι → ℝ) (hi : i < u.length) (k : ℕ) :
    toll a (block u (k+1) i) = charge (tape a u) i k := by
  have h : ∀ j < k+1, ((block u (k+1) i)[j]?).elim 1 a = tape a u (i+j) := by
    intro j hj
    rw [block_letter hi hj]
    rfl
  have hl := block_length hi (k+1)
  cases he : block u (k+1) i with
  | nil => simp_all
  | cons b w =>
    rw [he, List.length_cons, Nat.succ_inj] at hl
    rw [he] at h
    have hb : a b = tape a u i := by simpa using h 0 (by omega)
    have hw : value a w = trail (tape a u) (i+1) w.length := by
      apply value_trail
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (j+1) (by omega)
    rw [toll, charge, hb, hw, hl]

theorem block_product (u : List ι) (k : ℕ) (f : List ι → ℂ) :
    ((cyclic k u).map f).prod = ∏ i ∈ range u.length, f (block u k i) := by
  have h : ∀ w : List (List ι), (w.map f).prod =
      ∏ i ∈ range w.length, f ((w[i]?).getD []) := by
    intro w
    induction w with
    | nil => simp
    | cons b w ih =>
      rw [List.length_cons, prod_range_succ', List.map_cons, List.prod_cons, ih]
      simp [mul_comm]
  rw [h, cyclic_length]
  rfl

end RealMultipliers.Discount
