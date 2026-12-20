import BoundedRemainder.Information

/-!
Reduction from an arbitrary positive Fourier mode to the first mode.
The branch of the multiplier and the image cell determine the
original cell up to one bit, including at a boundary of either grid.
-/

noncomputable section

namespace BoundedRemainder

open Finset

def grid (n : ℕ) (x : ℝ) := ⌊(n:ℝ)*x⌋₊

def imageGrid (k R : ℕ) (x : ℝ) := grid R (k*x - grid k x)

theorem grid_bounds {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (grid n x : ℝ) ≤ n*x ∧ n*x < (grid n x : ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

theorem grid_overlap {x y : ℝ} {k r R : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r ≤ k*R) (hb : grid k x = grid k y)
    (he : imageGrid k R x = imageGrid k R y) : grid r x < grid r y + 2 := by
  have hx' := grid_bounds (sub_nonneg.mpr (grid_bounds hx k).1) R
  have hy' := grid_bounds (sub_nonneg.mpr (grid_bounds hy k).1) R
  unfold imageGrid at he
  rw [he, hb] at hx'
  have h : (k:ℝ)*R*(x-y) < 1 := by linarith
  have h' : (r:ℝ)*(x-y) < 1 := by
    by_cases hv : 0 ≤ x-y
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hv).trans_lt h
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hv)).trans_lt
        zero_lt_one
  have h'' : (grid r x : ℝ) < grid r y + 2 := by
    linarith [(grid_bounds hx r).1, (grid_bounds hy r).2]
  exact_mod_cast h''

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

theorem grid_entropy (hw : ∀ x ∈ s, 0 < w x) {k r R : ℕ} (hk : 0 < k)
    (hr : r ≤ k*R) (X : Ω → ℝ) (hx : ∀ x ∈ s, 0 ≤ X x ∧ X x < 1) :
    entropy s w (grid r ∘ X) ≤ entropy s w (imageGrid k R ∘ X) +
      mass s w * Real.log k + mass s w * Real.log 2 := by
  let f := imageGrid k R ∘ X
  let b := grid k ∘ X
  let g := grid r ∘ X
  have hb : ∀ x ∈ s, b x < k := by
    intro x h
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hx' := hx x h
    exact (Nat.floor_lt (mul_nonneg hk'.le hx'.1)).mpr
      (mul_lt_of_lt_one_right hk' hx'.2)
  have h₁ := refine_upper hw f (join f b) b hk hb
    (fun _ _ _ _ he he' => Prod.ext he he')
  have h₂ : entropy s w g ≤ entropy s w (join f b) + mass s w * Real.log 2 := by
    have hdet : ∀ x ∈ s, ∀ y ∈ s, join f b x = join f b y → g x % 2 = g y % 2 →
        g x = g y := by
      intro x h y h' eq ep
      have hb' := (Prod.mk.inj eq).2
      have he' := (Prod.mk.inj eq).1
      have hxy : g x < g y + 2 :=
        grid_overlap (hx x h).1 (hx y h').1 hr hb' he'
      have hyx : g y < g x + 2 :=
        grid_overlap (hx y h').1 (hx x h).1 hr hb'.symm he'.symm
      omega
    simpa using refine_upper hw (join f b) g (fun x => g x % 2)
      (by decide : 0 < 2) (fun _ _ => Nat.mod_lt _ (by decide)) hdet
  exact h₂.trans (add_le_add_left h₁ _)

/-- A uniform first-mode estimate at the ceiling of r/k incurs only
two log 2 terms for the pullback. -/
theorem grid_deficit (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    {k r : ℕ} (hk : 0 < k) (hr : k ≤ r) (X : Ω → ℝ)
    (hx : ∀ x ∈ s, 0 ≤ X x ∧ X x < 1) {a C : ℝ} (ha : 0 ≤ a)
    (h : let R := ⌈(r:ℝ) / k⌉₊
         a * Real.log R - C ≤ Real.log R - entropy s w (imageGrid k R ∘ X)) :
    a * Real.log ((r:ℝ) / k) - (C + 2 * Real.log 2) ≤
      Real.log r - entropy s w (grid r ∘ X) := by
  let R := ⌈(r:ℝ) / k⌉₊
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr' : (k:ℝ) ≤ r := by exact_mod_cast hr
  have hp := hk'.trans_le hr'
  have hlow : (r:ℝ) / k ≤ R := Nat.le_ceil _
  have hR := (div_pos hp hk').trans_le hlow
  have hsize : r ≤ k*R := by
    have h' := (div_le_iff₀ hk').mp hlow
    rw [mul_comm] at h'
    exact_mod_cast h'
  have hu : (R:ℝ) ≤ 2 * ((r:ℝ) / k) := by
    have h' : (R:ℝ) < (r:ℝ) / k + 1 := Nat.ceil_lt_add_one (div_pos hp hk').le
    linarith [(one_le_div hk').mpr hr']
  have hlog := Real.log_le_log hR hu
  rw [Real.log_mul (by norm_num) (div_pos hp hk').ne', Real.log_div hp.ne' hk'.ne'] at hlog
  have hcomp := mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hp hk') hlow) ha
  have hgrid := grid_entropy hw hk hsize X hx
  rw [hn] at hgrid
  change a * Real.log R - C ≤ Real.log R - entropy s w (imageGrid k R ∘ X) at h
  linarith

end BoundedRemainder
