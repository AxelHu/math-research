import DerivativeDecay.Alignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One block of the twisted transfer operator

The path space X need not be finite. The index j ranges over words
of a common length. The weights and the orthogonal factors are allowed
to vary with the path. No invariance of the weights under a change
of tail is assumed here.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Block (X J E : Type*) [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  pre : J → X → X
  p : X → J → ℝ
  M : X → J → E ≃ₗᵢ[ℝ] E
  pos : ∀ x j, 0 < p x j
  total : ∀ x, ∑ j, p x j = 1

namespace Block

variable (T : Block X J E) {h : X → ℝ} {F : X → E}

def average (f : X → ℝ) (x : X) : ℝ := ∑ j, T.p x j * f (T.pre j x)

def twist (F : X → E) (x : X) : E :=
  ∑ j, T.p x j • T.M x j (F (T.pre j x))

def rms (h : X → ℝ) (x : X) : ℝ := Real.sqrt (T.average (fun z => h z ^ 2) x)

def relative (x y : X) (j : J) : E →ₗᵢ[ℝ] E :=
  ((T.M x j).symm.trans (T.M y j)).toLinearIsometry

omit [Nonempty J] in
@[simp] theorem relative_apply (x y : X) (j : J) (v : E) :
    T.relative x y j (T.M x j v) = T.M y j v := by
  change T.M y j ((T.M x j).symm (T.M x j v)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

omit [Nonempty J] in
theorem rms_sq (h : X → ℝ) (x : X) :
    T.rms h x ^ 2 = T.average (fun z => h z ^ 2) x := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun j _ => mul_nonneg (T.pos x j).le (sq_nonneg _)

theorem rms_pos (hh : ∀ x, 0 < h x) (x : X) : 0 < T.rms h x := by
  apply Real.sqrt_pos_of_pos
  exact Finset.sum_pos (fun j _ => mul_pos (T.pos x j) (sq_pos_of_pos (hh _)))
    Finset.univ_nonempty

omit [Nonempty J] in
theorem rms_le_one (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    T.rms h x ≤ 1 := by
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [one_pow]
  calc
    _ ≤ ∑ j, T.p x j := Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (T.pos x j).le
        (pow_le_one₀ (hh _).1 (hh _).2)
    _ = _ := T.total x

/-- The two quadratic comparisons use the same normalizing factor. -/
def row (hh : ∀ x, 0 < h x) (hF : ∀ x, ‖F x‖ ≤ h x) (x : X) : Row J E where
  p := T.p x
  v := fun j => (T.rms h x)⁻¹ • T.M x j (F (T.pre j x))
  h := fun j => h (T.pre j x) / T.rms h x
  pos := T.pos x
  total := T.total x
  bound := by
    intro j
    have hx := T.rms_pos hh x
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
      LinearIsometryEquiv.norm_map, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hF _) hx.le
  square := by
    have hx := T.rms_pos hh x
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    change T.average (fun z => h z ^ 2) x / T.rms h x ^ 2 ≤ 1
    rw [← T.rms_sq, div_self (pow_ne_zero 2 hx.ne')]

theorem row_mean (hh : ∀ x, 0 < h x) (hF : ∀ x, ‖F x‖ ≤ h x) (x : X) :
    (T.row hh hF x).mean = (T.rms h x)⁻¹ • T.twist F x := by
  simp only [Row.mean, row, twist, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem norm_mean (hh : ∀ x, 0 < h x) (hF : ∀ x, ‖F x‖ ≤ h x) (x : X) :
    ‖(T.row hh hF x).mean‖ = ‖T.twist F x‖ / T.rms h x := by
  rw [T.row_mean, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (T.rms_pos hh x).le), inv_mul_eq_div]

theorem twist_le_rms (hh : ∀ x, 0 < h x) (hF : ∀ x, ‖F x‖ ≤ h x) (x : X) :
    ‖T.twist F x‖ ≤ T.rms h x := by
  have hb := (T.row hh hF x).mean_norm_le_one
  rw [T.norm_mean, div_le_iff₀ (T.rms_pos hh x), one_mul] at hb
  exact hb

theorem average_le_rms (hh : ∀ x, 0 < h x) (x : X) :
    T.average h x ≤ T.rms h x := by
  have hx := T.rms_pos hh x
  have hb : 0 ≤ ∑ j, T.p x j * (h (T.pre j x) - T.rms h x) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (T.pos x j).le (sq_nonneg _)
  simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hb
  have hmid : (∑ j, T.p x j * (2 * h (T.pre j x) * T.rms h x)) =
      2 * T.average h x * T.rms h x := by
    rw [average, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hmid, ← Finset.sum_mul, T.total, one_mul] at hb
  have hsq := T.rms_sq h x
  unfold average at hsq
  rw [← hsq] at hb
  exact le_of_mul_le_mul_right (by nlinarith : T.average h x * T.rms h x ≤
    T.rms h x * T.rms h x) hx

end Block

end
end DerivativeDecay
