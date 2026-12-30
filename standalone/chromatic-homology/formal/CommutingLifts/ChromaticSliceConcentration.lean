module
public import CommutingLifts.ChromaticSliceRows

/-!
# Dispersed labels vanish and two adjacent star relations propagate the zero
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}

variable {b : V → ℕ} {i j k : V}

/-- There is a column with just one active pair whenever no exterior
entry reaches half the adjusted weight. -/
theorem Relations.dispersed (hu : Relations N r u) (hij : i ≠ j)
    (hi : b i = 0) (hj : b j = 0) (hw : (∑ l, b l) + r ≤ N)
    (hd : ∀ k, 2 * b k < (∑ l, b l) + r) : u i j b = 0 := by
  let w := (∑ l, b l) + r
  let s := N - w / 2
  let t := N + 1 - (w+1) / 2
  have hw' : w ≤ N := hw
  have hpos : 0 < w := by have := hd i; unfold w; omega
  have hs : s ≤ N := Nat.sub_le _ _
  have h1 (k) : s + b k ≤ N := by
    have h : 2 * b k < w := hd k
    unfold s; omega
  have h2 (k) : t + b k ≤ N := by
    have h : 2 * b k < w := hd k
    unfold t; omega
  have eq := hu.test hij hi hj hs h2 (by unfold s t; omega) (by unfold s t w; omega)
  have h3 (k) : ¬ N < s + b k := (h1 k).not_gt
  simpa [h3] using eq

/-- A test column with exactly one additional active pair. -/
theorem Relations.swap (hu : Relations N r u) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : b i = 0) (hj : b j = 0) (hk : b k = 0) {s t x : ℕ}
    (hs : s ≤ N) (hst : N < s+t) (hsx : N < s+x) (htx : t+x ≤ N)
    (hb : ∀ l, s + b l ≤ N) (hw : (∑ l, b l) + x + s + t + r = 2*N+1) :
    u i j (b + dot k x) + u i k (b + dot j t) = 0 := by
  have h1 : (b + dot k x) i = 0 := by simp [hi, dot_ne hik]
  have h2 : (b + dot k x) j = 0 := by simp [hj, dot_ne hjk]
  have h3 (l) : t + (b + dot k x) l ≤ N := by
    by_cases hl : l = k
    · subst l; simpa [hk] using htx
    simp only [Pi.add_apply, dot_ne hl, add_zero]
    have := hb l
    omega
  have eq := hu.test hij h1 h2 hs h3 hst (by simpa [sum_add_distrib] using hw)
  rw [sum_eq_single_of_mem k (mem_univ k)] at eq
  · have he : u i k (b + dot k x + dot j t) = u i k (b + dot j t) := by
      have h := hu.erase i k (b + dot j t) 0 x
      have hz : dot i 0 = 0 := by ext; simp [dot]
      rw [hz, add_zero, add_right_comm b] at h
      exact h
    simpa [hk, hsx, he] using eq
  · intro l _ hl
    simp [dot_ne hl, (hb l).not_gt]

/-- When the fixed part has two units to spare at every entry,
use the second star followed by the first in the opposite order.
The step at the right endpoint lands in a dispersed state. -/
theorem Relations.concentrated (hu : Relations N r u) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : b i = 0) (hj : b j = 0) (hk : b k = 0)
    {B : ℕ} (hB : (∑ l, b l) + r = B) (hsmall : ∀ l, b l + 2 ≤ B)
    {x : ℕ} (hlo : B ≤ x) (hhi : x + B ≤ N) : u i j (b + dot k x) = 0 := by
  have hpos : 2 ≤ B := by have := hsmall i; omega
  suffices h : ∀ d x, x + B + d = N → B ≤ x → u i j (b + dot k x) = 0 from
    h (N-(x+B)) x (by omega) hlo
  intro d
  induction d with
  | zero =>
    intro y hy hy'
    have h0 := hu.swap hij hik hjk hi hj hk (s := N+2-B) (t := B-1) (x := y)
      (by omega) (by omega) (by omega) (by omega)
      (fun l ↦ by have := hsmall l; omega) (by omega)
    have hd : u i k (b + dot j (B-1)) = 0 := by
      apply hu.dispersed hik (by simp [hi, dot_ne hij]) (by simp [hk, dot_ne hjk.symm])
      · simp only [Pi.add_apply, sum_add_distrib, dot_total]; omega
      intro l
      simp only [Pi.add_apply, sum_add_distrib, dot_total]
      by_cases hl : l = j
      · subst l; rw [dot_same, hj]; omega
      rw [dot_ne hl]
      have := hsmall l
      omega
    simpa [hd] using h0
  | succ d ih =>
    intro y hy hy'
    have h0 := hu.swap hij hik hjk hi hj hk (s := N+2-B) (t := N-1-y) (x := y)
      (by omega) (by omega) (by omega) (by omega)
      (fun l ↦ by have := hsmall l; omega) (by omega)
    have h1 := hu.swap hik hij hjk.symm hi hk hj (s := N+1-B) (t := y+1) (x := N-1-y)
      (by omega) (by omega) (by omega) (by omega)
      (fun l ↦ by have := hsmall l; omega) (by omega)
    rw [ih (y+1) (by omega) (by omega), add_zero] at h1
    simpa [h1] using h0

end ChromaticSlice

end
end CommutingLifts
