import RealMultipliers.Rows

/-! A key and a mask at every selected position. The two occurrences of a
mask are k places apart. For each window a different involution preserves
its letters and reverses the transposition at the center. -/

noncomputable section
namespace RealMultipliers.Keys
open Rows Blocks Finset

variable {ι : Type*} {S : Finset ℕ} {ℓ k i j : ℕ}

abbrev Key (S : Finset ℕ) := Bool × (S → Bool)

def flip (k i : ℕ) (x : Key S) : Key S :=
  (!x.1, fun p => if k + p.val < i then !(x.2 p) else x.2 p)

theorem twice (k i : ℕ) (x : Key S) : flip k i (flip k i x) = x := by
  apply Prod.ext
  · simp [flip]
  · funext p
    unfold flip
    simp only
    split <;> simp

def relabel (S : Finset ℕ) (k i : ℕ) : Key S ≃ Key S :=
  ⟨flip k i, flip k i, twice k i, twice k i⟩

def left (R F : ι) (x : Key S) (p : ℕ) : ι :=
  if h : p ∈ S then if x.2 ⟨p,h⟩ then F else R else R

def right (R G : ι) (x : Key S) (p : ℕ) : ι :=
  if h : p ∈ S then if x.2 ⟨p,h⟩ = x.1 then R else G else R

def rail (ℓ : ℕ) (w : ℕ → ι) : List ι := List.ofFn (fun p : Fin ℓ => w p.val)

def center (R F G : ι) (e s : Bool) : List ι :=
  if e = s then [F,G,R] else [F,R,G]

def front (ℓ : ℕ) (R F G : ι) (e : Bool) (x : Key S) : List ι :=
  List.replicate (ℓ+3) R ++
    (rail ℓ (left R F x) ++ (center R F G e x.1 ++ rail ℓ (right R G x)))

theorem left_fixed (R F : ι) (x : Key S) {p : ℕ} (h : i ≤ k+p) :
    left R F x p = left R F (flip k i x) p := by
  simp [left, flip, Nat.not_lt.mpr h]

theorem right_fixed (R G : ι) (x : Key S) {p : ℕ} (h : k+p < i) :
    right R G x p = right R G (flip k i x) p := by
  simp [right, flip, h]

theorem center_fixed (R F G : ι) (x : Key S) (k i : ℕ) :
    center R F G false x.1 = center R F G true (flip k i x).1 := by
  unfold center flip
  cases x.1 <;> rfl

@[simp] theorem center_len (R F G : ι) (e s : Bool) :
    (center R F G e s).length = 3 := by unfold center; split <;> rfl

@[simp] theorem rail_len (w : ℕ → ι) (ℓ : ℕ) : (rail ℓ w).length = ℓ := by
  simp [rail]

@[simp] theorem front_len (R F G : ι) (e : Bool) (x : Key S) (ℓ : ℕ) :
    (front ℓ R F G e x).length = 3*ℓ+6 := by
  simp only [front, List.length_append, List.length_replicate, center_len, rail_len]
  omega

theorem front_prefix (R F G : ι) (e : Bool) (x : Key S) (ℓ : ℕ) :
    (front ℓ R F G e x).take (ℓ+3) = List.replicate (ℓ+3) R := by
  unfold front
  rw [List.take_append_of_le_length (by simp)]
  simp

theorem marker_step (R F G : ι) (s : Bool) :
    Swaps 1 (center R F G false s) (center R F G true s) := by
  cases s with
  | false => exact Swaps.step [F] G R []
  | true => exact Swaps.step [F] R G []

theorem front_step (R F G : ι) (x : Key S) (ℓ : ℕ) :
    Swaps 1 (front ℓ R F G false x) (front ℓ R F G true x) := by
  simpa only [front, List.append_assoc] using
    (marker_step R F G x.1).context (List.replicate (ℓ+3) R ++ rail ℓ (left R F x))
      (rail ℓ (right R G x))

end RealMultipliers.Keys
