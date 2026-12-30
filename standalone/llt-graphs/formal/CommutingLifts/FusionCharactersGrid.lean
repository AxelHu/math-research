module
public import CommutingLifts.FusionCharactersSwitch

/-!
# The square of shuffles from the alternating path and from the separated path
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

abbrev Path := ℕ → Row
abbrev Grid := ℕ → ℕ → Row

/-- Adjacent horizontal and vertical steps can trade places by the strip involution. -/
def Tile (T : Grid) (i j : ℕ) : Prop :=
  T i (j+1) = toggle (T i j) (T (i+1) j) (T (i+1) (j+1))

theorem Tile.flip {T : Grid} {i j : ℕ} (h : Tile T i j) :
    T (i+1) j = toggle (T i j) (T i (j+1)) (T (i+1) (j+1)) := by
  rw [show T i (j+1) = _ from h, toggle_twice]

theorem tile_iff {T : Grid} {i j : ℕ} :
    Tile T i j ↔ T (i+1) j = toggle (T i j) (T i (j+1)) (T (i+1) (j+1)) := by
  refine ⟨Tile.flip, fun h => ?_⟩
  unfold Tile
  rw [h, toggle_twice]

/-- Fill one further diagonal at a time. -/
def band (l u : Path) : ℕ → Path
  | 0 => l
  | 1 => u
  | k+2 => fun j => toggle (band l u (k+1) j) (band l u k (j+1))
      (band l u (k+1) (j+1))

def mirror (l u : Path) : Path := fun j => toggle (l j) (u j) (l (j+1))

def diagonal (l u : Path) : Grid := fun i j =>
  if j ≤ i then band l u (i-j) j else band l (mirror l u) (j-i) i

variable (l u : Path)

theorem diagonal_left (i j : ℕ) (h : j ≤ i) :
    diagonal l u i j = band l u (i-j) j := ite_eq_left h

theorem diagonal_right (i j : ℕ) (h : i ≤ j) :
    diagonal l u i j = band l (mirror l u) (j-i) i := by
  rcases h.eq_or_lt with rfl | h
  · simp [diagonal, band]
  · exact ite_eq_right (by omega)

@[simp] theorem diagonal_even (i : ℕ) : diagonal l u i i = l i := by
  simp [diagonal, band]

@[simp] theorem diagonal_odd (i : ℕ) : diagonal l u (i+1) i = u i := by
  simp [diagonal, band]

@[simp] theorem diagonal_mirror (i : ℕ) : diagonal l u i (i+1) = mirror l u i := by
  simp [diagonal, band]

theorem diagonal_tile (i j : ℕ) : Tile (diagonal l u) i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · unfold Tile
    rw [diagonal_right l u i (j+1) (by omega), diagonal_right l u i j (by omega),
        diagonal_right l u (i+1) j (by omega), diagonal_right l u (i+1) (j+1) (by omega),
        show j+1-i = j-(i+1)+2 by omega, show j-i = j-(i+1)+1 by omega,
        show j+1-(i+1) = j-(i+1)+1 by omega]
    rw [band]
  · simp [Tile, mirror]
  · rw [tile_iff, diagonal_left l u (i+1) j (by omega), diagonal_left l u i j (by omega),
        diagonal_left l u i (j+1) (by omega), diagonal_left l u (i+1) (j+1) (by omega),
        show i+1-j = i-(j+1)+2 by omega, show i-j = i-(j+1)+1 by omega,
        show i+1-(j+1) = i-(j+1)+1 by omega]
    rw [band]

/-- Fill the rectangle given its bottom and right sides. The first
argument of the recursive function counts steps back from the right side. -/
def corner (A B : Path) : ℕ → ℕ → Row
  | 0, j => B j
  | i+1, 0 => A (i+1)
  | i+1, j+1 => toggle (corner A B (i+1) j) (corner A B i j) (corner A B i (j+1))

def separate (A B : Path) (n : ℕ) : Grid :=
  fun i j => corner (fun k => A (n-k)) B (n-i) j

variable {n : ℕ} {A B : Path}

theorem separate_top (A B : Path) (n j : ℕ) : separate A B n n j = B j := by
  simp [separate, corner]

theorem separate_base (h : A n = B 0) (i : ℕ) (hi : i ≤ n) :
    separate A B n i 0 = A i := by
  rcases hi.eq_or_lt with rfl | hlt
  · rw [separate_top, h]
  · unfold separate
    rw [show n-i = n-(i+1)+1 by omega, corner]
    simp only [show n-(n-(i+1)+1) = i by omega]

theorem separate_tile (A B : Path) (hi : i < n) (j : ℕ) :
    Tile (separate A B n) i j := by
  unfold Tile separate
  rw [show n-i = n-(i+1)+1 by omega, corner]

end FusionCharacters

end
end CommutingLifts
