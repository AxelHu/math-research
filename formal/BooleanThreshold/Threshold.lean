import BooleanThreshold.BinaryLaw

/-! Elementary threshold inequalities, with independent conventions at the
two endpoints. The right comparison uses a rational factor in place of
the exponentially small correction. Indices count draws after the first. -/

noncomputable section
namespace BooleanThreshold

def signal (j : ℕ) (y : ℝ) := 1 - (1-y)^j

def kernel (j : ℕ) (y : ℝ) := (1-y)*signal j y

def accept (closed : Bool) (a b : ℝ) : ℝ :=
  if a < b ∨ (closed = true ∧ a = b) then 1 else 0

def threshold (left right : Bool) (b y : ℝ) :=
  accept left b y * accept right y (1/2)

variable {y b : ℝ} {i j k : ℕ}

theorem signal_bounds (hy : 0 ≤ y) (hu : y ≤ 1) (j : ℕ) :
    0 ≤ signal j y ∧ signal j y ≤ 1 := by
  unfold signal
  have h₀ := pow_nonneg (sub_nonneg.mpr hu) j
  have h₁ := pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self (1:ℝ) hy) (n := j)
  constructor <;> linarith

theorem signal_upper (hy : 0 ≤ y) (hu : y ≤ 1) (j : ℕ) : signal j y ≤ j*y := by
  unfold signal
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := (signal_bounds hy hu j).1
    unfold signal at h
    nlinarith only [ih,mul_nonneg hy h]

theorem miss_bound (hu : y ≤ 1) (j : ℕ) :
    (1-y)^j * (1+j*y) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    have hj : 0 ≤ (j:ℝ) := by positivity
    have h : (1-y) * (1+((j:ℝ)+1)*y) ≤ 1+(j:ℝ)*y := by
      nlinarith only [mul_nonneg (show 0 ≤ (j:ℝ)+1 by linarith) (sq_nonneg y)]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hu) j)).trans ih

theorem signal_lower (hu : y ≤ 1) (j : ℕ) :
    (j:ℝ)*y ≤ (1+j*y)*signal j y := by
  unfold signal
  nlinarith only [miss_bound hu j]

theorem signal_small (hy : 0 ≤ y) (hu : y ≤ 1) (hj : 0 < j)
    (hsmall : (j:ℝ)*y ≤ 1) (i : ℕ) :
    signal i y ≤ (2*(i:ℝ)/j)*signal j y := by
  have h₁ : (j:ℝ)*y ≤ 2*signal j y := by
    apply (signal_lower hu j).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (signal_bounds hy hu j).1
  apply (signal_upper hy hu i).trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < j)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) i)]

theorem signal_large (hy : 0 ≤ y) (hu : y ≤ 1) (hb : 0 < b)
    (hk : 0 < k) (hbig : b ≤ y) : 1 ≤ (1+1/((k:ℝ)*b))*signal k y := by
  have h₁ : (k:ℝ)*b ≤ (1+(k:ℝ)*b)*signal k y := by
    have h₂ := mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg (α := ℝ) k)
    have h₃ := mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (signal_bounds hy hu k).2)
    nlinarith only [h₃,signal_lower hu k]
  field_simp
  nlinarith only [h₁]

theorem threshold_middle (hy : 0 ≤ y) (hu : y ≤ 1) (c : Bool) :
    -2*kernel 1 y ≤ accept c y (1/2) - (1-y) ∧
    accept c y (1/2) - (1-y) ≤ 2*kernel 1 y := by
  unfold kernel signal accept
  rw [pow_one]
  split
  · next h =>
      have hh : y ≤ 1/2 := h.elim le_of_lt (fun e => e.2.le)
      constructor <;> nlinarith
  · next h =>
      have hh : 1/2 ≤ y := le_of_not_gt (fun he => h (Or.inl he))
      constructor <;> nlinarith

theorem threshold_point (hy : 0 ≤ y) (hu : y ≤ 1) (hb : 0 < b)
    (hj : 0 < j) (hk : 0 < k) (hsize : (j:ℝ)*b ≤ 1) (i : ℕ) (l r : Bool) :
    kernel i y - (2*(i:ℝ)/j)*kernel j y - 2*kernel 1 y ≤ threshold l r b y ∧
    threshold l r b y ≤ (1+1/((k:ℝ)*b))*kernel k y + 2*kernel 1 y := by
  have hz : 0 ≤ 1-y := sub_nonneg.mpr hu
  have h₁ : 0 ≤ kernel 1 y := mul_nonneg hz (signal_bounds hy hu 1).1
  have h₂ : 0 ≤ (2*(i:ℝ)/j)*kernel j y :=
    mul_nonneg (by positivity) (mul_nonneg hz (signal_bounds hy hu j).1)
  unfold threshold
  by_cases hc : b < y ∨ (l = true ∧ b = y)
  · have hbig : b ≤ y := hc.elim le_of_lt (fun e => e.2.le)
    rw [show accept l b y = 1 from if_pos hc,one_mul]
    have hlow : kernel i y ≤ 1-y :=
      mul_le_of_le_one_right hz (signal_bounds hy hu i).2
    have hhigh : 1-y ≤ (1+1/((k:ℝ)*b))*kernel k y := by
      unfold kernel
      nlinarith only [mul_le_mul_of_nonneg_left (signal_large hy hu hb hk hbig) hz]
    have ht := threshold_middle hy hu r
    constructor <;> linarith only [h₂,hlow,hhigh,ht.1,ht.2]
  · rw [show accept l b y = 0 from if_neg hc,zero_mul]
    have hsmall : y ≤ b := le_of_not_gt (fun he => hc (Or.inl he))
    have h₃ := (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) j)).trans hsize
    have hlow : kernel i y ≤ (2*(i:ℝ)/j)*kernel j y := by
      unfold kernel
      nlinarith only [mul_le_mul_of_nonneg_left (signal_small hy hu hj h₃ i) hz]
    have hhigh : 0 ≤ (1+1/((k:ℝ)*b))*kernel k y :=
      mul_nonneg (by positivity) (mul_nonneg hz (signal_bounds hy hu k).1)
    constructor <;> linarith only [h₁,hlow,hhigh]

end BooleanThreshold
