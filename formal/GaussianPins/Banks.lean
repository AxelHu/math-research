import GaussianPins.Round

/-!
# Two banks of digits, separated in the plane
-/
noncomputable section
open Complex Set
namespace GaussianPins

def denom : ℝ := 250000000001

lemma denom_pos : 0 < denom := by norm_num [denom]

lemma turn_integral (i : Fin 2) : lattice ((denom:ℂ) * (turn i : ℂ)) := by
  by_cases e : i = 0
  · exact ⟨250000000001,0,by simp [denom,turn,e],by simp [denom,turn,e]⟩
  exact ⟨249999999999,1000000,by norm_num [denom,turn,twist,e,Complex.mul_re],
    by norm_num [denom,turn,twist,e,Complex.mul_im]⟩

def bankSize (m : ℕ) := 2*((2*m+1)*(2*m+1))
def unpack (m : ℕ) : Fin (bankSize m) ≃ Fin 2 × Index m := finProdFinEquiv.symm

variable {m : ℕ}

def offset (m : ℕ) (i : Fin 2) : ℂ := if i = 0 then 0 else 5*(m:ℂ)

def bank (m : ℕ) (i : Fin 2) (j : Index m) : ℂ :=
  denom * (offset m i + (turn i:ℂ) * grid m j)

def digits (m : ℕ) (a : Fin (bankSize m)) : ℂ := bank m (unpack m a).1 (unpack m a).2

lemma pack_bank (i : Fin 2) (j : Index m) : digits m ((unpack m).symm (i,j)) = bank m i j := by
  simp [digits]

lemma bank_lattice (i : Fin 2) (j : Index m) : lattice (bank m i j) := by
  have ho : lattice (offset m i) := by
    by_cases e : i = 0
    · exact ⟨0,0,by simp [offset,e],by simp [offset,e]⟩
    exact ⟨5*m,0,by simp [offset,e],by simp [offset,e]⟩
  have hr : lattice (denom:ℂ) := ⟨250000000001,0,by simp [denom],by simp [denom]⟩
  rw [bank,mul_add,← mul_assoc _ (turn i:ℂ)]
  exact (hr.mul ho).add ((turn_integral i).mul (grid_lattice m j))

lemma bank_bd (i : Fin 2) (j : Index m) : ‖bank m i j‖ ≤ denom * (7*(m:ℝ)) := by
  have ho : ‖offset m i‖ ≤ 5*(m:ℝ) := by
    unfold offset
    split <;> simp
  rw [bank,norm_mul,Complex.norm_real,Real.norm_of_nonneg denom_pos.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) denom_pos.le
  rw [norm_mul,Circle.norm_coe,one_mul]
  linarith [grid_bound m j]

lemma bank_gap (hm : 1 ≤ (m:ℝ)) (a b : Fin (bankSize m)) (hne : a ≠ b) :
    denom ≤ dist (digits m a) (digits m b) := by
  have hs : unpack m a ≠ unpack m b := (unpack m).injective.ne hne
  unfold digits
  generalize unpack m a = x at *
  generalize unpack m b = y at *
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  simp only
  rw [Complex.dist_eq,bank,bank,← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg denom_pos.le]
  apply le_mul_of_one_le_right denom_pos.le
  by_cases e : i = k
  · subst k
    have h : j ≠ l := fun hj => hs (by rw [hj])
    rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,Circle.norm_coe,one_mul]
    simpa [Complex.dist_eq] using grid_gap m j l h
  · have h : ‖offset m i - offset m k‖ = 5*(m:ℝ) := by
      have hx : i = 0 ∨ k = 0 := by omega
      rcases hx with rfl|rfl
      · simp [offset,Ne.symm e]
      · simp [offset,e]
    let u := (turn i:ℂ)*grid m j
    let w := (turn k:ℂ)*grid m l
    have hu : ‖u‖ ≤ 2*(m:ℝ) := by simpa [u] using grid_bound m j
    have hw : ‖w‖ ≤ 2*(m:ℝ) := by simpa [w] using grid_bound m l
    rw [add_sub_add_comm]
    have hx := norm_sub_norm_le (offset m i - offset m k) (-(u-w))
    rw [sub_neg_eq_add,norm_neg,h] at hx
    change 1 ≤ ‖offset m i - offset m k + (u-w)‖
    linarith [norm_sub_le u w]

lemma bank_project (v : Circle) (i : Fin 2) (j : Index m) :
    project v (bank m i j) =
      project v ((denom:ℂ)*offset m i) + denom * project (v * turn i) (grid m j) := by
  rw [bank,mul_add,project,project,project,mul_add,Complex.add_re]
  rw [mul_left_comm (v:ℂ) (denom:ℂ) ((turn i:ℂ)*_),← mul_assoc (v:ℂ) (turn i:ℂ)]
  simp [Complex.mul_re]

end GaussianPins
