import ProjectiveMultipliers.Conjugating
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Six complex traces. An intermediate value argument on seven
successive systems of real linear equations suffices in place of
all 64 sign choices. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

private def tr (A : Lift) : Mat →ₗ[ℝ] ℂ where
  toFun X := (X * mat A).trace
  map_add' X Y := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' r X := by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl

private def constraint (H : Fin 6 → Lift) (k : ℕ) (i : Fin 6) : Mat →ₗ[ℝ] ℝ :=
  if i.val < k then Complex.reLm.comp (tr (H i)) else Complex.imLm.comp (tr (H i))

private def meets (H : Fin 6 → Lift) (k : ℕ) (X : Mat) : Prop :=
  ∀ i, constraint H k i X = 0

private theorem bridge (H : Fin 6 → Lift) {k : ℕ} (hk : k < 6) :
    ∃ X : Mat, X ≠ 0 ∧ meets H k X ∧ meets H (k+1) X := by
  let L : Mat →ₗ[ℝ] ((Fin 6 → ℝ) × ℝ) :=
    (LinearMap.pi (constraint H k)).prod (Complex.reLm.comp (tr (H ⟨k,hk⟩)))
  have hn : L.ker ≠ ⊥ := by
    intro he
    have hf := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp only [Mat, Module.finrank_matrix, Complex.finrank_real_complex, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_self, Fintype.card_fin] at hf
    omega
  obtain ⟨X,hX,hne⟩ := (Submodule.ne_bot_iff L.ker).mp hn
  have h : L X = 0 := hX
  have hf : meets H k X := fun i => congrFun (congrArg Prod.fst h) i
  refine ⟨X,hne,hf,?_⟩
  intro i
  by_cases hi : i.val = k
  · have he : i = ⟨k,hk⟩ := Fin.ext hi
    rw [he,constraint, if_pos (show (⟨k,hk⟩ : Fin 6).val < k+1 by omega)]
    exact congrArg Prod.snd h
  · have he := hf i
    simpa only [constraint, show i.val < k+1 ↔ i.val < k by omega] using he

private def q (X : Mat) : ℝ := X.det.im

private theorem q_smul (r : ℝ) (X : Mat) : q (r • X) = r^2 * q X := by
  simp only [q, Matrix.det_fin_two, Matrix.smul_apply, Complex.real_smul,
    Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem q_rotate (X : Mat) : q (Complex.I • X) = -q X := by
  simp [q, Complex.I_sq]

private theorem real_trace {H : Fin 6 → Lift} {k : ℕ} {X : Mat} (h : meets H k X)
    (i : Fin 6) : ((X * mat (H i)).trace^2).im = 0 := by
  have hi := h i
  unfold constraint at hi
  split at hi
  · change (X * mat (H i)).trace.re = 0 at hi
    simp [pow_two,Complex.mul_im,hi]
  · change (X * mat (H i)).trace.im = 0 at hi
    simp [pow_two,Complex.mul_im,hi]

private theorem rotate_meets {H : Fin 6 → Lift} {X : Mat} (h : meets H 0 X) :
    meets H 6 (Complex.I • X) := by
  intro i
  have hi := h i
  rw [constraint,if_neg (Nat.not_lt_zero _)] at hi
  rw [constraint,if_pos i.isLt]
  change (X * mat (H i)).trace.im = 0 at hi
  change ((Complex.I • X) * mat (H i)).trace.re = 0
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.I_mul_re, hi, neg_zero]

private theorem segment {H : Fin 6 → Lift} {k : ℕ} {X Y : Mat}
    (hx : meets H k X) (hy : meets H k Y) (ha : q X < 0) (hb : 0 < q Y) :
    ∃ Z : Mat, Z ≠ 0 ∧ meets H k Z ∧ q Z = 0 := by
  let F (t : ℝ) := q ((1-t) • X + t • Y)
  have hf : Continuous F := by
    simp only [F,q,Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,
      Complex.real_smul,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    fun_prop
  have h0 : F 0 < 0 := by
    have he : (1-(0:ℝ)) • X + (0:ℝ) • Y = X := by
      ext i j
      simp [Matrix.smul_apply]
    unfold F
    rw [he]
    exact ha
  have h1 : 0 < F 1 := by
    have he : (1-(1:ℝ)) • X + (1:ℝ) • Y = Y := by
      ext i j
      simp [Matrix.smul_apply]
    unfold F
    rw [he]
    exact hb
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1 by exact zero_le_one)
    hf.continuousOn (show (0:ℝ) ∈ Set.Ioo (F 0) (F 1) from ⟨h0,h1⟩)
  refine ⟨(1-t) • X + t • Y, ?_, ?_, he⟩
  · intro hz
    have heq := congrArg q (eq_neg_of_add_eq_zero_left hz)
    have hm : q (-(t • Y)) = q (t • Y) := by simp [q, Matrix.det_fin_two]
    rw [q_smul, hm, q_smul] at heq
    have hp : 0 < t^2 * q Y := mul_pos (sq_pos_of_pos ht.1) hb
    have hn : (1-t)^2 * q X < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr ht.2)) ha
    nlinarith
  · intro i
    rw [map_add,map_smul,map_smul,hx i,hy i,smul_zero,smul_zero,add_zero]

/-- Without any genericity hypotheses one obtains a nonzero matrix
whose determinant and six trace squares are real. It may be singular. -/
theorem six_real (H : Fin 6 → Lift) :
    ∃ X : Mat, X ≠ 0 ∧ X.det.im = 0 ∧ ∀ i, ((X * mat (H i)).trace^2).im = 0 := by
  by_contra hn
  have nz {k : ℕ} {X : Mat} (hx : X ≠ 0) (hm : meets H k X) : q X ≠ 0 :=
    fun hq => hn ⟨X,hx,hq,real_trace hm⟩
  have sign {k : ℕ} {X Y : Mat} (hx : X ≠ 0) (hy : Y ≠ 0)
      (hs : meets H k X) (ht : meets H k Y) : 0 < q X ↔ 0 < q Y := by
    constructor
    · intro hp
      by_contra hn'
      obtain ⟨Z,hz,hm,he⟩ := segment ht hs (lt_of_le_of_ne (not_lt.mp hn') (nz hy ht)) hp
      exact nz hz hm he
    · intro hp
      by_contra hn'
      obtain ⟨Z,hz,hm,he⟩ := segment hs ht (lt_of_le_of_ne (not_lt.mp hn') (nz hx hs)) hp
      exact nz hz hm he
  obtain ⟨X,hx,hm,_⟩ := bridge H (show 0 < 6 by decide)
  have chain (k : ℕ) (hk : k ≤ 6) : ∀ Y : Mat, Y ≠ 0 → meets H k Y → (0 < q X ↔ 0 < q Y) := by
    induction k with
    | zero => exact fun _ hy ht => sign hx hy hm ht
    | succ k ih =>
      obtain ⟨Z,hz,h₁,h₂⟩ := bridge H (show k < 6 by omega)
      exact fun _ hy ht => (ih (by omega) Z hz h₁).trans (sign hz hy h₂ ht)
  have hf := chain 6 le_rfl (Complex.I • X) (smul_ne_zero Complex.I_ne_zero hx) (rotate_meets hm)
  rw [q_rotate] at hf
  rcases (nz hx hm).lt_or_gt with hneg | hpos
  · exact (not_lt.mpr hneg.le) (hf.mpr (neg_pos.mpr hneg))
  · exact (not_lt.mpr (neg_nonpos.mpr hpos.le)) (hf.mp hpos)

/-- The parameter exclusion needed on a six-tuple in general position. -/
def excludesSingular (H : Fin 6 → Lift) : Prop :=
  ∀ X : Mat, X ≠ 0 → (∀ i, ((X * mat (H i)).trace^2).im = 0) → X.det ≠ 0

theorem six_normalized {H : Fin 6 → Lift} (h : excludesSingular H) :
    ∃ X : Lift, ∀ i, traceSq (X * H i) = conj (traceSq (X * H i)) := by
  obtain ⟨B,hb,hd,ht⟩ := six_real H
  have hne := h B hb ht
  let c := B.det⁻¹ ^ ((2:ℂ)⁻¹)
  have hc : c^2 = B.det⁻¹ := Complex.cpow_ofNat_inv_pow _ 2
  have hdet : (c • B).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hne]
  refine ⟨⟨c • B,hdet⟩,?_⟩
  intro i
  simp only [traceSq,mat,SpecialLinearGroup.coe_mul, Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,mul_pow,hc,map_mul,map_inv₀,Complex.conj_eq_iff_im.mpr hd,
    Complex.conj_eq_iff_im.mpr (ht i)]

end ProjectiveMultipliers
