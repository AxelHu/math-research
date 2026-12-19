import PencilComponents.Forms
import Mathlib.Tactic.NormNum

/-! Compare the dimensions of the pencil families. Geometry is needed
to identify the component and tangent dimensions with these expressions. -/
namespace PencilComponents

def dimFamily (v k d s e : ℕ) : ℤ :=
  2 * (forms v d : ℤ) + forms v e - 5 + (k : ℤ) * (s+1)

def dimTangent (v k d s e : ℕ) : ℤ :=
  2 * (forms v (d+e) : ℤ) - 4 + (k : ℤ) * (s+1)

def outputDim (v k D : ℕ) : ℤ := 2*(forms v D : ℤ) + 2*k - 4

def inputDim (v k D : ℕ) : ℤ := 2*(v : ℤ) + (k : ℤ)*(D+1) - 4

theorem tangent_gap {v e : ℕ} (hv : 2 ≤ v) (k d s : ℕ) :
    dimFamily v k d s e < dimTangent v k d s e ↔ 0 < e := by
  cases e with
  | zero =>
    simp only [dimFamily, dimTangent, Nat.add_zero, forms_zero]
    omega
  | succ e =>
    have tr := translate hv d (e+1)
    have inc := forms_strict hv (show d < d+(e+1) by omega)
    unfold dimFamily dimTangent
    omega

private theorem chord_int {v D j : ℕ} (hv : 2 ≤ v) (hj : 1 ≤ j) (hD : j ≤ D) :
    ((D : ℤ)-1) * ((forms v j : ℤ)-v) ≤ ((j : ℤ)-1) * ((forms v D : ℤ)-v) := by
  have lo : v ≤ forms v j := by
    simpa only [forms_one hv] using (forms_strict hv).monotone hj
  have hi := lo.trans ((forms_strict hv).monotone hD)
  have h := chord hv (Nat.sub_le_sub_right hD 1)
  rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel (hj.trans hD)] at h
  have cast := Int.ofNat_le.mpr h
  simpa only [Int.natCast_mul, Int.ofNat_eq_natCast, Int.natCast_sub hj,
    Int.natCast_sub (hj.trans hD), Int.natCast_sub lo, Int.natCast_sub hi,
    Int.cast_ofNat, Nat.cast_one] using cast

theorem interior_chord {v d s D e : ℕ} (k : ℕ) (hv : 2 ≤ v)
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hsD : s < D) (h : D = d*s + e) :
    ((D : ℤ)-1) * dimFamily v k d s e <
      ((D : ℤ)-s) * outputDim v k D + ((s : ℤ)-1) * inputDim v k D := by
  have ds : d ≤ d*s := Nat.le_mul_of_pos_right d (by omega)
  have dD : d ≤ D := by omega
  have eD : e+1 ≤ D := by omega
  have low := chord_int hv hd dD
  have high := chord_int hv (by omega : 1 ≤ e+1) eD
  have trans := translate hv 1 e
  rw [forms_one hv, Nat.add_comm 1 e] at trans
  have tr : ((forms v e : ℤ)-1) ≤ (forms v (e+1) : ℤ)-v := by omega
  have tail := mul_le_mul_of_nonneg_left tr (by omega : 0 ≤ (D : ℤ)-1)
  have fd : v < forms v D := by
    simpa only [forms_one hv] using forms_strict hv (show 1 < D by omega)
  have delta : 0 < ((D : ℤ)-s+((d : ℤ)-1)*((s : ℤ)-2))*((forms v D : ℤ)-v) := by
    apply mul_pos _ (by omega)
    exact add_pos_of_pos_of_nonneg (by omega) (mul_nonneg (by omega) (by omega))
  have deq : (D : ℤ) = (d : ℤ)*s+e := by rw [h]; simp
  unfold dimFamily inputDim outputDim
  rw [deq] at low high tail delta ⊢
  rw [Nat.cast_add, Nat.cast_one] at high
  linarith only [low, high, tail, delta]

theorem interior_smaller {v d s D e : ℕ} (k : ℕ) (hv : 2 ≤ v)
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hsD : s < D) (h : D = d*s + e) :
    dimFamily v k d s e < max (outputDim v k D) (inputDim v k D) := by
  have bound := interior_chord k hv hd hs hsD h
  by_contra! hn
  have l := mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hn)
    (by omega : 0 ≤ (D : ℤ)-s)
  have r := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hn)
    (by omega : 0 ≤ (s : ℤ)-1)
  linarith only [l,r,bound]

/-- Every admissible family has one of the endpoint dimensions or
is strictly smaller than their maximum. -/
theorem largest {v k d s D e : ℕ} (hv : 2 ≤ v) (hD : 2 ≤ D)
    (hd : 1 ≤ d) (h : D = d*s + e) (valid : (d = D ∧ s = 1) ∨ 2 ≤ s) :
    dimFamily v k d s e ≤ max (outputDim v k D) (inputDim v k D) := by
  rcases valid with ⟨rfl, rfl⟩ | hs
  · have he : e = 0 := by simp at h; omega
    apply le_trans _ (le_max_left _ _)
    simp only [he, dimFamily, outputDim, forms_zero, Nat.cast_one]
    linarith
  have ds : s ≤ d*s := Nat.le_mul_of_pos_left s hd
  by_cases eq : s = D
  · subst s
    have de : d = 1 := by
      by_contra hne
      have := Nat.mul_le_mul_right D (by omega : 2 ≤ d)
      omega
    have he : e = 0 := by rw [de, one_mul] at h; omega
    apply le_trans _ (le_max_right _ _)
    simp only [dimFamily, de, he, forms_one hv, forms_zero, Nat.cast_one, inputDim]
    omega
  exact le_of_lt (interior_smaller k hv hd hs (by omega) h)

theorem four_ternary_cubics :
    outputDim 3 4 3 = 24 ∧ inputDim 3 4 3 = 18 ∧
    dimFamily 3 4 1 2 1 = 16 ∧ dimTangent 3 4 1 2 1 = 20 := by
  decide +kernel

end PencilComponents
