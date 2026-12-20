import TangentChains.MarkedBody

/-! Unit vectors supporting the nested balls. Choosing the first
coordinate separately makes the lengths of the successive normal
projections exactly geometric. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ} {t : ℝ}

def rho (t : ℝ) := Real.sqrt (1-t^2)

def tilt (t : ℝ) (j : Fin n) : ℝ := if j.val = 0 then -1 else rho t

def moving (t : ℝ) (i j : Fin n) : ℝ :=
  if j ≤ i then tilt t j * t^(i.val-j.val) else 0

def supportPoint (t : ℝ) (j : Fin n) := center j + ∑ i, moving t i j

theorem rho_sq (ht : 0 ≤ t) (hb : t < 1/2) : (rho t)^2 = 1 - t^2 := by
  apply Real.sq_sqrt
  nlinarith only [ht,hb]

theorem rho_small (ht : 0 < t) (hb : t < 1/2) : rho t < 1 := by
  nlinarith only [rho_sq ht.le hb,sq_pos_of_ne_zero ht.ne']

theorem rho_two (ht : 0 ≤ t) (hb : t < 1/2) : 1 ≤ rho t + rho t * t := by
  have hs : 0 ≤ rho t := Real.sqrt_nonneg _
  have hu : rho t ≤ 1 := by nlinarith only [rho_sq ht hb,sq_nonneg t]
  have hl : 1-t^2 ≤ rho t := by nlinarith only [hs,hu,rho_sq ht hb]
  have hx : 1 ≤ (1-t^2) * (1+t) := by
    have h' : 0 ≤ 1 - t - t^2 := by nlinarith only [ht,hb]
    linarith only [mul_nonneg ht h']
  linarith only [hx,mul_le_mul_of_nonneg_right hl (add_nonneg zero_le_one ht)]

theorem moving_self (t : ℝ) (i : Fin n) : moving t i i = tilt t i := by
  simp [moving]

theorem moving_step (ht : 0 ≤ t) (hb : t < 1/2) (i k : Fin n)
    (hk : k.val+1 = i.val) (j : Fin n) :
    (moving t i j)^2 = t^2 * (moving t k j)^2 + if j = i then 1-t^2 else 0 := by
  by_cases he : j = i
  · subst j
    rw [moving_self,moving,if_neg (show ¬i ≤ k by omega),if_pos rfl,
      tilt,if_neg (show i.val ≠ 0 by omega),rho_sq ht hb]
    ring
  rw [if_neg he,add_zero]
  by_cases hj : j ≤ k
  · rw [moving,moving,if_pos (show j ≤ i by omega),if_pos hj,
      show i.val - j.val = k.val - j.val + 1 by omega,pow_succ]
    ring
  rw [moving,moving,if_neg (show ¬j ≤ i by omega),if_neg hj]
  ring

theorem moving_sq (ht : 0 ≤ t) (hb : t < 1/2) (i : Fin n) : sq (moving t i) = 1 := by
  have he (a : ℕ) : ∀ k : Fin n, k.val = a → sq (moving t k) = 1 := by
    induction a with
    | zero =>
      intro k hk
      have hrow : moving t k = row k := by
        funext j
        by_cases hj : j = k
        · subst j
          rw [moving_self]
          simp [tilt,row,orientation,hk]
        rw [moving,if_neg (show ¬j ≤ k by omega),row,if_neg hj]
      rw [hrow,row_sq]
    | succ a ih =>
      intro k hk
      let l : Fin n := ⟨a,by omega⟩
      have hl := ih l rfl
      unfold sq at hl ⊢
      simp_rw [moving_step ht hb k l hk.symm]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hl]
      simp
  exact he _ i rfl

theorem support_mem (ht : 0 ≤ t) (hb : t < 1/2) : (supportPoint t : Vec n) ∈ body n :=
  ⟨moving t,fun i => ⟨(moving_sq ht hb i).le,fun _ hj => if_neg (not_le.mpr hj)⟩,
    fun _ => rfl⟩

end TangentChains.Marked
