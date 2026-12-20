import TwoStrips.Heat

/-!
# Exact real lifts from a finite set of small circle representatives
-/

namespace TwoStrips
noncomputable section

def IntegralReal (x : ℝ) : Prop := ∃ n : ℤ, x = n

theorem IntegralReal.eq_zero {x : ℝ} (h : IntegralReal x) (hs : |x| < 1) : x = 0 := by
  obtain ⟨n, rfl⟩ := h
  by_contra hn
  have hn' : n ≠ 0 := by exact_mod_cast hn
  have h₁ : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
  exact hs.not_ge h₁

def Lifts (U V : ℤ) (x : ℝ) (X : GridValues) : Prop :=
  ∀ i j, IntegralReal (X i j - (U : ℝ)^i * (V : ℝ)^j * x)

def Small (a : ℕ) (X : GridValues) (i j : ℕ) : Prop :=
  |X i j| < 1 / ((a : ℝ) + 2)

variable {a n i j : ℕ} {U V : ℤ} {x : ℝ} {X : GridValues}

theorem Lifts.exact_heat (ha : 0 < a) (hUV : (a : ℤ)*U = 1+V)
    (hx : Lifts U V x X) (hs : InTriangle (Small a X) i j 1) :
    Heat a X i j := by
  have h₀ : |X i j| < 1 / ((a : ℝ)+2) := hs.base
  have h₁ : |X (i+1) j| < 1 / ((a : ℝ)+2) := hs 1 0 (by decide)
  have h₂ : |X i (j+1)| < 1 / ((a : ℝ)+2) := hs 0 1 (by decide)
  have hz : IntegralReal ((a : ℝ)*X (i+1) j - (X i j + X i (j+1))) := by
    obtain ⟨b, hb⟩ := hx i j
    obtain ⟨c, hc⟩ := hx (i+1) j
    obtain ⟨d, hd⟩ := hx i (j+1)
    refine ⟨(a : ℤ)*c-(b+d), ?_⟩
    push_cast
    rw [← hb, ← hc, ← hd, pow_succ, pow_succ]
    have h : (a : ℝ)*(U : ℝ) = 1+V := by exact_mod_cast hUV
    linear_combination ((U : ℝ)^i * (V : ℝ)^j * x) * h
  apply sub_eq_zero.mp
  apply hz.eq_zero
  calc
    _ ≤ |(a : ℝ)*X (i+1) j| + |X i j + X i (j+1)| := abs_sub _ _
    _ ≤ (a : ℝ)*|X (i+1) j| + (|X i j| + |X i (j+1)|) := by
      rw [abs_mul, Nat.abs_cast]
      exact add_le_add le_rfl (abs_add_le _ _)
    _ < (a : ℝ)*(1/(a+2)) + (1/(a+2) + 1/(a+2)) :=
      add_lt_add (mul_lt_mul_of_pos_left h₁ (by positivity)) (add_lt_add h₀ h₂)
    _ = 1 := by field_simp; ring

/-- At a = 2 use S-S². In the strictly contracting case use S. -/
def filtered (a : ℕ) (X : GridValues) : ℕ → GridValues
  | 0 => X
  | n+1 => fun i j => if a = 2 then
      filtered a X n (i+1) j - filtered a X n (i+2) j
    else filtered a X n (i+1) j

def liftMultiplier (a : ℕ) (U : ℤ) : ℤ := if a = 2 then U*(1-U) else U

theorem Lifts.filtered (h : Lifts U V x X) (a n : ℕ) :
    Lifts U V ((liftMultiplier a U : ℝ)^n * x) (TwoStrips.filtered a X n) := by
  induction n with
  | zero => simpa [TwoStrips.filtered] using h
  | succ n ih =>
    intro i j
    obtain ⟨b, hb⟩ := ih (i+1) j
    obtain ⟨c, hc⟩ := ih (i+2) j
    rw [TwoStrips.filtered, pow_succ]
    split
    next ha =>
      refine ⟨b-c, ?_⟩
      rw [Int.cast_sub, ← hb, ← hc, pow_succ, pow_add]
      simp only [liftMultiplier, ha, if_true, Int.cast_mul, Int.cast_sub, Int.cast_one]
      ring
    next ha =>
      refine ⟨b, ?_⟩
      rw [← hb, pow_succ]
      simp only [liftMultiplier, ha, if_false]
      ring

theorem filtered_heat (ha : 0 < a) (hUV : (a : ℤ)*U = 1+V)
    (hx : Lifts U V x X)
    (hs : InTriangle (Small a X) i j (2*n+1)) : Heat a (filtered a X n) i j := by
  induction n generalizing i j with
  | zero => exact hx.exact_heat ha hUV hs
  | succ n ih =>
    have h₁ := ih (hs.shift 1 0 (2*n+1) (by omega))
    have h₂ := ih (hs.shift 2 0 (2*n+1) (by omega))
    simp only [Heat, filtered, Nat.add_zero] at h₁ h₂ ⊢
    split
    · linarith
    · exact h₁

theorem critical_step {Y : GridValues}
    (h₀ : Heat 2 Y i j) (h₁ : Heat 2 Y (i+1) j) (h₂ : Heat 2 Y i (j+1)) :
    4*(Y (i+1) j - Y (i+2) j) = Y i j - Y i (j+2) := by
  norm_num [Heat] at h₀ h₁ h₂
  linarith

end
end TwoStrips
